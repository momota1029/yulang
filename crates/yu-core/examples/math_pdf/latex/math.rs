//! Lower the MathML emitted by Yumark. Outer alignments and equation tags
//! belong to the document writer. A cell may contain several sibling atoms.
mod annotations;
mod row;
mod symbols;

use super::escape;
use roxmltree::{Document, Node};

type Element<'a> = Node<'a, 'a>;
type Tex = Result<String, String>;

pub(super) fn formula(xml: &str) -> Result<String, String> {
    let wrapped = format!("<formula>{xml}</formula>");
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
    render(root)
}

fn space(n: Element<'_>) -> Result<&'static str, String> {
    match (n.attribute("width"), n.attributes().len(), n.has_children()) {
        (Some("0.166667em"), 1, false) => Ok(r"\,"),
        (Some("1em"), 1, false) => Ok(r"\quad"),
        (Some("2em"), 1, false) => Ok(r"\qquad"),
        _ => Err("expected an empty <mspace> of width 0.166667em, 1em or 2em".into()),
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
        "mrow" | "msqrt" | "mtable" | "mtr" | "mtd" => None,
        _ => return Err(format!("unsupported MathML element <{tag}>")),
    };
    if let Some(count) = arity
        && n.children().filter(Node::is_element).count() != count
    {
        return Err(format!("expected {count} children in <{tag}>"));
    }
    for attr in n.attributes() {
        match (tag, attr.name(), attr.value()) {
            ("mpadded", "data-yu", _) => (),
            ("mo", "form", "prefix")
            | ("mo", "movablelimits" | "stretchy", "true" | "false")
            | ("mo", "class", "brace" | "wide")
            | ("mi", "mathvariant", "script")
            | ("mover", "accent", "true" | "false")
            | ("munder", "accentunder", "true" | "false")
            | ("mrow", "displaystyle", "true" | "false")
            | ("mrow", "scriptlevel", "0")
            | ("mfrac", "linethickness", "0")
            | ("mtable", "columnalign", "left") => (),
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
        "mi" | "mn" | "mo" => symbols::token(n, text),
        "mspace" => space(n).map(str::to_owned),
        "mtext" => Ok(format!("\\text{{{}}}", human_text(text)?)),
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
fn human_text(text: &str) -> Tex {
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
