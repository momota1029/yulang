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

fn space(n: Element<'_>) -> Result<&'static str, String> {
    match (n.attribute("width"), n.attributes().len(), n.has_children()) {
        (Some("0.166667em"), 1, false) => Ok(r"\,"),
        (Some("0.222222em"), 1, false) => Ok(r"\:"),
        (Some("0.277778em"), 1, false) => Ok(r"\;"),
        (Some("0.333333em"), 1, false) => Ok(r"\mkern6mu"),
        (Some("0.444444em"), 1, false) => Ok(r"\allowbreak\mkern8mu"),
        (Some("0.666667em"), 1, false) => Ok(r"\allowbreak\mkern12mu"),
        (Some("-0.166667em"), 1, false) => Ok(r"\!"),
        (Some("1em"), 1, false) => Ok(r"\quad"),
        (Some("2em"), 1, false) => Ok(r"\qquad"),
        _ => Err("expected a supported empty <mspace>".into()),
    }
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
            | ("mo", "class", "brace" | "wide")
            | ("mi", "mathvariant", "script")
            | ("mi", "class", "normal")
            | ("mrow", "class", "sans")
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

fn render(n: Element<'_>) -> Tex {
    let tag = n.tag_name().name();
    let text = n.text().unwrap_or("");
    match tag {
        "mi" if n.attribute("mathvariant") == Some("script") => {
            if !matches!(text.as_bytes(), [b'A'..=b'Z']) {
                return Err("expected one script capital".into());
            }
            Ok(format!("\\mathscr{{{text}}}"))
        }
        "mo" if n.has_attribute("minsize") => fixed_delimiter(n),
        "mi" | "mn" | "mo" => symbols::token(n, text),
        "mspace" => space(n).map(str::to_owned),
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
