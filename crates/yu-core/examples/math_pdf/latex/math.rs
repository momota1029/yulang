//! Lower the MathML emitted by Yumark. Outer alignments and equation tags
//! belong to the document writer. A cell may contain several sibling atoms.
mod annotations;
mod bookmark;
mod row;
mod symbols;

use super::escape;
use roxmltree::{Document, Node};

type Element<'a> = Node<'a, 'a>;
type Tex = Result<String, String>;

pub(super) fn text_symbol(c: char) -> Tex {
    symbols::symbol(c)
}

pub(super) fn formula(xml: &str) -> Result<String, String> {
    convert(xml, false, render)
}

pub(super) fn display_cell(xml: &str) -> Tex {
    convert(xml, true, render)
}

pub(super) fn heading(xml: &str) -> Tex {
    convert(xml, false, |root| {
        let math = render(root)?;
        let title = bookmark::text(root);
        Ok(format!(r"\texorpdfstring{{$ {math} $}}{{{title}}}"))
    })
}

fn convert(xml: &str, display: bool, output: impl FnOnce(Element<'_>) -> Tex) -> Tex {
    let mode = if display { " display='block'" } else { "" };
    let wrapped = format!("<formula{mode}>{xml}</formula>");
    let doc = Document::parse(&wrapped).map_err(|e| format!("invalid MathML: {e}"))?;
    let root = doc.root_element();
    for node in root.descendants().skip(1) {
        if node.ancestors().nth(128).is_some() {
            return Err("MathML nesting is too deep for LaTeX export".into());
        }
        if node.is_element() {
            validate(node)?;
        } else if !node.is_text()
            || (!node.text().unwrap_or("").trim().is_empty()
                && !matches!(
                    node.parent().unwrap().tag_name().name(),
                    "mi" | "mn" | "mo" | "mtext"
                ))
        {
            return Err("expected MathML elements, found non-token content".into());
        }
    }
    output(root)
}

fn space(n: Element<'_>) -> Tex {
    if let Some(data) = n.attribute("data-hspace")
        && n.attributes().len() == 2
        && !n.has_children()
        && let Some(width) = n.attribute("width")
        && let Some(gap) = super::super::scene::array::horizontal_space(data, width)
    {
        return Ok(format!(r"\hspace{{{}}}", gap.length(true)));
    }
    match (n.attribute("width"), n.attributes().len(), n.has_children()) {
        (Some("0.166667em"), 1, false) => Ok(r"\,"),
        (Some("0.222222em"), 1, false) => Ok(r"\:"),
        (Some("0.277778em"), 1, false) => Ok(r"\;"),
        (Some("0.333333em"), 1, false) => Ok(r"\mkern6mu"),
        (Some("0.333333em"), 2, false) if n.attribute("class") == Some("word") => Ok(r"\ "),
        (Some("0.444444em"), 1, false) => Ok(r"\allowbreak\mkern8mu"),
        (Some("0.666667em"), 1, false) => Ok(r"\allowbreak\mkern12mu"),
        (Some("-0.166667em"), 1, false) => Ok(r"\!"),
        (Some("1em"), 1, false) => Ok(r"\quad"),
        (Some("2em"), 1, false) => Ok(r"\qquad"),
        _ => Err("expected a supported empty <mspace>".into()),
    }
    .map(str::to_owned)
}

fn variant_limit(n: Element<'_>) -> Option<&'static str> {
    if !n.has_tag_name("mo")
        || n.attributes().len() != 3
        || n.attribute("form") != Some("prefix")
        || n.attribute("movablelimits") != Some("true")
        || n.text() != Some("lim")
    {
        return None;
    }
    Some(match n.attribute("class")? {
        "varprojlim" => r"\varprojlim",
        "varinjlim" => r"\varinjlim",
        "varlimsup" => r"\varlimsup",
        "varliminf" => r"\varliminf",
        _ => return None,
    })
}

fn validate(n: Element<'_>) -> Result<(), String> {
    let tag = n.tag_name().name();
    let arity = match tag {
        "mpadded" => Some(1),
        "mspace" => return space(n).map(|_| ()),
        "mi" | "mn" | "mo" | "mtext" => Some(0),
        "mfrac" | "mroot" | "msup" | "msub" | "mover" | "munder" => Some(2),
        "msubsup" | "munderover" => Some(3),
        "mrow" | "menclose" | "msqrt" | "mtable" | "mtr" | "mtd" => None,
        _ => return Err(format!("unsupported MathML element <{tag}>")),
    };
    if let Some(count) = arity
        && n.children().filter(Node::is_element).count() != count
    {
        return Err(format!("expected {count} children in <{tag}>"));
    }
    if tag == "mo" && (n.has_attribute("minsize") || n.has_attribute("maxsize")) {
        return fixed_delimiter(n).map(|_| ());
    }
    if tag == "mo" && (n.has_attribute("separator") || n.attribute("fence") == Some("true")) {
        return row::validate_divider(n);
    }
    if variant_limit(n).is_some() {
        return Ok(());
    }
    if tag == "mo" && n.attributes().len() == 2 {
        let spacing = match n.text() {
            Some("⟺" | "⟹" | "⟸") => Some("0.555556em"),
            Some("mod") => Some("0.277778em"),
            _ => None,
        };
        if spacing.is_some() && n.attribute("lspace") == spacing && n.attribute("rspace") == spacing
        {
            return Ok(());
        }
    }
    if tag == "mo"
        && n.text() == Some(":")
        && ((n.attributes().len() == 1 && n.attribute("form") == Some("infix"))
            || (n.attributes().len() == 2
                && n.attribute("lspace") == Some("0.111111em")
                && n.attribute("rspace") == Some("0.333333em")))
    {
        return Ok(());
    }
    for attr in n.attributes() {
        match (tag, attr.name(), attr.value()) {
            ("mtable", "data-array", _) if n.attributes().len() == 1 => (),
            ("mtable", "data-smallmatrix", "true") if n.attributes().len() == 1 => (),
            ("mtr", "data-rowgap", value)
                if n.attributes().len() == 1
                    && super::super::scene::array::row_gap(value).is_some() =>
            {
                ()
            }
            ("mtable", "data-ams-split", "true")
                if n.attributes().len() == 2
                    && n.attribute("columnalign") == Some("right left") =>
            {
                ()
            }
            ("mtd", "columnspan", value)
                if n.attributes().len() == 1 && yu_syntax::yumark_array::span(value).is_some() =>
            {
                ()
            }
            ("mrow", "scriptlevel", "1" | "2") if n.attribute("displaystyle") == Some("false") => {
                ()
            }
            ("mrow", "class", "bin")
                if n.attributes().len() == 1 && n.first_element_child().is_some() => {}
            ("mrow", "class", "paired") if n.attributes().len() == 1 => (),
            ("mpadded", "data-yu", _) => (),
            ("mover", "data-yu", _) if !n.has_attribute("accent") => (),
            ("menclose", "notation", "updiagonalstrike" | "box") => (),
            ("mo", "fence", "false") if matches!(n.text(), Some("|" | "‖")) => (),
            ("mo", "form", "prefix")
            | (
                "mtext",
                "data-ref",
                "ref" | "ref*" | "eqref" | "text-ref" | "text-ref*" | "link" | "link-page",
            )
            | ("mo", "movablelimits" | "stretchy", "true" | "false")
            | ("mo", "class", "brace" | "wide" | "varnothing" | "dots")
            | ("mi", "mathvariant", "script" | "normal")
            | ("mi", "class", "normal")
            | ("mrow", "class", "sans" | "infer")
            | ("mtable", "class", "premises")
            | ("mover", "accent", "true" | "false")
            | ("munder", "accentunder", "true" | "false")
            | ("mrow", "displaystyle", "true" | "false")
            | ("mrow", "scriptlevel", "0")
            | ("mfrac", "linethickness", "0")
            | ("mtable", "scriptlevel", "1")
            | ("mtable", "columnalign", "left" | "center" | "right left") => (),
            _ => {
                return Err(format!(
                    "unsupported MathML attribute {} on <{tag}>",
                    attr.name()
                ));
            }
        }
    }
    Ok(())
}

// Fixed delimiters are independent atoms. A matching pair must not
// become a stretchy left/right group, even at the edges of an mrow.
fn fixed_delimiter(n: Element<'_>) -> Tex {
    let size = match n.attribute("minsize") {
        Some("1.2em") => "big",
        Some("1.8em") => "Big",
        Some("2.4em") => "bigg",
        Some("3em") => "Bigg",
        _ => return Err("unsupported fixed delimiter size".into()),
    };
    if n.attributes().len() != 2 || n.attribute("minsize") != n.attribute("maxsize") {
        return Err("expected matching minsize and maxsize".into());
    }
    let text = n.text().unwrap_or("");
    if text == "∣" {
        return Ok(format!("\\{size}m|"));
    }
    let side = match text {
        "(" | "[" | "{" | "⟨" | "⌊" | "⌈" => "l",
        ")" | "]" | "}" | "⟩" | "⌋" | "⌉" => "r",
        "|" | "‖" | "/" | "\\" | "↑" | "↓" | "↕" | "⇑" | "⇓" | "⇕" => "",
        _ => return Err("expected a fixed delimiter".into()),
    };
    let symbol = if text == "\\" {
        r"\backslash".to_owned()
    } else {
        symbols::token(n, text)?
    };
    Ok(format!("\\{size}{side}{symbol}"))
}

fn children(n: Element<'_>) -> Vec<Element<'_>> {
    n.children().filter(Node::is_element).collect()
}

fn is_inference(n: Element<'_>) -> bool {
    n.has_tag_name("mrow") && n.attribute("class") == Some("infer")
}

// Only a whole, unnumbered inference display becomes a paragraph. A
// rule in a larger formula still belongs to the enclosing environment.
pub(super) fn is_mathpar(root: Element<'_>) -> bool {
    if !root.has_tag_name("mrow") || root.attributes().len() != 0 {
        return false;
    }
    let mut seen = false;
    for child in root.children().filter(Node::is_element) {
        if is_inference(child) {
            seen = true;
        } else if !child.has_tag_name("mspace") {
            return false;
        }
    }
    seen
}

fn premise_list(n: Element<'_>, separator: &str) -> Tex {
    let rows = children(n);
    let [row] = rows.as_slice() else {
        return Err("expected one row of premises".into());
    };
    let cells = children(*row);
    if !row.has_tag_name("mtr")
        || cells.is_empty()
        || cells
            .iter()
            .any(|c| !c.has_tag_name("mtd") || c.attributes().len() != 0)
    {
        return Err("expected a list of inference premises".into());
    }
    let terms = cells
        .into_iter()
        .map(|cell| row::sequence(&children(cell)))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(terms.join(separator))
}

fn rule_side(n: Element<'_>) -> Tex {
    if n.has_tag_name("mrow")
        && n.attributes().len() == 0
        && let [table] = children(n).as_slice()
        && table.has_tag_name("mtable")
        && table.attribute("class") == Some("premises")
    {
        return premise_list(*table, r" \\ ");
    }
    render(n)
}

fn inference(n: Element<'_>) -> Tex {
    let items = children(n);
    let (body, option) = match items.as_slice() {
        [body] => (*body, String::new()),
        [body, label] if label.has_tag_name("mtext") && label.attributes().len() == 0 => {
            let label = escape(label.text().unwrap_or(""))?;
            let option = if label.chars().all(|c| c.is_alphanumeric() || c == '-') {
                format!("[Right={label}]")
            } else {
                format!("[Right={{{label}}}]")
            };
            (*body, option)
        }
        _ => return Err("expected an inference rule and an optional name".into()),
    };
    let (top, bottom) = if body.has_tag_name("mfrac") && body.attributes().len() == 0 {
        let pair = children(body);
        (rule_side(pair[0])?, rule_side(pair[1])?)
    } else if body.has_tag_name("mrow") {
        (String::new(), rule_side(body)?)
    } else {
        return Err("expected premises and conclusion of an inference rule".into());
    };
    Ok(format!(r"\inferrule*{option}{{{top}}}{{{bottom}}}"))
}

fn render(n: Element<'_>) -> Tex {
    if let Some(operator) = variant_limit(n) {
        return Ok(operator.into());
    }
    let tag = n.tag_name().name();
    let text = n.text().unwrap_or("");
    match tag {
        "mi" if n.attribute("mathvariant") == Some("normal") => {
            if text.is_empty() || !text.bytes().all(|b| b.is_ascii_alphanumeric()) {
                return Err("expected upright letters or digits".into());
            }
            Ok(format!(r"\mathrm{{{text}}}"))
        }
        "mi" if n.attribute("mathvariant") == Some("script") => {
            if !matches!(text.as_bytes(), [b'A'..=b'Z']) {
                return Err("expected one script capital".into());
            }
            Ok(format!("\\mathscr{{{text}}}"))
        }
        "mo" if n.has_attribute("minsize") => fixed_delimiter(n),
        "mo" if n.attribute("class") == Some("dots") => {
            if !matches!(text, "…" | "⋯") || n.attributes().len() != 1 {
                return Err("expected an automatic ellipsis".into());
            }
            Ok(r"\dots".into())
        }
        "mo" if n.attribute("class") == Some("varnothing") => {
            if text != "∅" || n.attributes().len() != 1 {
                return Err("expected an alternate empty set".into());
            }
            Ok(r"\varnothing".into())
        }
        "mi" | "mn" | "mo" => symbols::token(n, text),
        "mspace" => space(n),
        "mtext" if n.has_attribute("data-ref") => {
            let command = n.attribute("data-ref").unwrap();
            if matches!(command, "link" | "link-page") {
                let (key, caption) = text.split_once(' ').ok_or("missing math link caption")?;
                if key.is_empty() || key.contains(char::is_whitespace) || caption.trim().is_empty()
                {
                    return Err("invalid math link".into());
                }
                let label = format!("\0math:label:{key}\0");
                let page = if command == "link-page" {
                    format!(r"\,{{\scriptsize p.\pageref*{{{label}}}}}")
                } else {
                    String::new()
                };
                return Ok(format!(
                    r"\text{{\hyperref[{label}]{{{}}}{page}}}",
                    human_text(caption)?
                ));
            }
            if text.is_empty() || text.contains(char::is_whitespace) {
                return Err("invalid math reference".into());
            }
            // The index knows the original TeX key only after scanning the
            // entire document. NUL is not legal inside XML character data.
            if let Some(cmd) = command.strip_prefix("text-") {
                Ok(format!("\\text{{\0math:{cmd}:{text}\0}}"))
            } else {
                Ok(format!("\0math:{command}:{text}\0"))
            }
        }
        "mtext" => Ok(format!("\\text{{{}}}", human_text(text)?)),
        "mrow" if n.attribute("class") == Some("bin") => {
            let body = row::typeset(n, &children(n))?;
            Ok(format!(r"\mathbin{{{body}}}"))
        }
        "mrow" if n.attribute("class") == Some("paired") => row::paired_matrix(&children(n)),
        "mrow" if is_inference(n) => inference(n),
        "mtable" if n.attribute("class") == Some("premises") => premise_list(n, r" \qquad "),
        "mrow" if n.attribute("class") == Some("sans") => {
            let body = row::typeset(n, &children(n))?;
            Ok(format!(r"\mathsf{{{body}}}"))
        }
        "formula" | "mrow" => row::typeset(n, &children(n)),
        "mpadded" => {
            let style = n
                .attribute("data-yu")
                .and_then(super::super::scene::Highlight::parse)
                .ok_or("invalid math highlight")?;
            let [r, g, b] = style.ink;
            let [i, j, k] = style.fill;
            let pad = f64::from(style.pad) / 1000.;
            let mut body = render(children(n)[0])?;
            if style.heavy {
                body = format!(r"\bm{{{body}}}");
            }
            Ok(format!(
                r"{{\setlength{{\fboxsep}}{{{pad}pt}}\colorbox[RGB]{{{i},{j},{k}}}{{\color[RGB]{{{r},{g},{b}}}${body}$}}}}"
            ))
        }
        "mfrac" => row::fraction(n, "", false),
        "mtable" => row::matrix(n, "matrix", None),
        "menclose" if n.attribute("notation") == Some("box") => {
            Ok(format!("\\boxed{{{}}}", row::sequence(&children(n))?))
        }
        "menclose" if n.attribute("notation") == Some("updiagonalstrike") => {
            // \not negates only the next operator. A cancellation mark
            // also has to span whole expressions (including fractions).
            let terms = children(n);
            let value = row::sequence(&terms)?;
            if terms.len() == 1 && terms[0].tag_name().name() == "mo" {
                Ok(format!("\\not {value}"))
            } else {
                Ok(format!("\\cancel{{{value}}}"))
            }
        }
        "msqrt" => Ok(format!("\\sqrt{{{}}}", row::sequence(&children(n))?)),
        "mroot" => {
            let parts = children(n);
            Ok(format!(
                "\\sqrt[{{{}}}]{{{}}}",
                render(parts[1])?,
                render(parts[0])?
            ))
        }
        "msup" | "msub" | "msubsup" | "munder" | "mover" | "munderover" => {
            annotations::typeset(n, &children(n))
        }
        _ => Err(format!("unexpected MathML element <{tag}>")),
    }
}

// Superscript digits can occur in a named operator. Keep their text size
// relative to the operator even under pdfLaTeX with an 8-bit text font.
pub(super) fn human_text(text: &str) -> Tex {
    let mut out = String::new();
    let mut start = 0;
    for (i, c) in text.char_indices() {
        if let Some(digit) = "⁰¹²³⁴⁵⁶⁷⁸⁹".chars().position(|d| c == d) {
            out.push_str(&escape(&text[start..i])?);
            out.push_str(&format!("\\textsuperscript{{{digit}}}"));
            start = i + c.len_utf8();
        }
    }
    out.push_str(&escape(&text[start..])?);
    Ok(out)
}

#[cfg(test)]
mod tests;

#[test]
fn explicit_script_sizes_survive_fractions_without_leaking_into_the_next_atom() {
    for (level, style) in [("1", "scriptstyle"), ("2", "scriptscriptstyle")] {
        let source = format!(
            "<mrow displaystyle='false' scriptlevel='{level}'><mfrac><mi>x</mi><mi>y</mi></mfrac></mrow><mi>z</mi>"
        );
        assert_eq!(
            formula(&source).unwrap(),
            format!(r"{{\{style} \frac{{x}}{{y}}}} z")
        );
        assert!(formula(&source.replace("false", "true")).is_err());
    }
    assert!(formula("<mrow displaystyle='false' scriptlevel='3'><mi>x</mi></mrow>").is_err());
}

#[test]
fn fixed_delimiters_keep_both_size_and_direction() {
    let pair = |size: &str| {
        format!(
            "<mo minsize='{size}' maxsize='{size}'>(</mo><mi>x</mi><mo minsize='{size}' maxsize='{size}'>)</mo>"
        )
    };
    for (size, name) in [
        ("1.2em", "big"),
        ("1.8em", "Big"),
        ("2.4em", "bigg"),
        ("3em", "Bigg"),
    ] {
        assert_eq!(
            formula(&pair(size)).unwrap(),
            format!("\\{name}l( x \\{name}r)")
        );
    }
    assert_eq!(
        formula("<mo minsize='1.2em' maxsize='1.2em'>{</mo>").unwrap(),
        r"\bigl\{"
    );
    assert_eq!(
        formula("<mo minsize='1.2em' maxsize='1.2em'>\\</mo>").unwrap(),
        r"\big\backslash"
    );
    for xml in [
        pair("2em"),
        pair("1.2em").replace("maxsize='1.2em'", ""),
        pair("1.2em").replace("maxsize='1.2em'", "maxsize='3em'"),
        pair("1.2em").replace(">(<", ">a<"),
        pair("1.2em").replace("minsize", "style"),
    ] {
        assert!(formula(&xml).is_err());
    }
}
