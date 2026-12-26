//! A heading needs a text spelling in the PDF outline. Build it from the
//! same validated atoms as the formula, before any TeX macros are emitted.
use super::Element;
use unicode_normalization::UnicodeNormalization;

pub(super) fn text(node: Element<'_>) -> String {
    let mut plain = String::new();
    append(node, &mut plain);
    let mut out = String::new();
    for c in plain.trim().chars() {
        match c {
            '\\' => out.push_str(r"\textbackslash{}"),
            '~' => out.push_str(r"\textasciitilde{}"),
            '^' => out.push_str(r"\textasciicircum{}"),
            '{' | '}' | '$' | '%' | '#' | '&' | '_' => {
                out.push('\\');
                out.push(c);
            }
            '\n' | '\t' | '\r' => out.push(' '),
            _ => out.push(c),
        }
    }
    out
}

fn append(node: Element<'_>, out: &mut String) {
    let kind = node.tag_name().name();
    if matches!(kind, "mi" | "mn" | "mo" | "mtext") {
        // The identity of a styled letter survives in the printed branch.
        // Use base letters in the outline, including Greek capitals.
        for c in node.text().unwrap_or_default().chars() {
            match c {
                '\u{1d400}'..='\u{1d7ff}' => out.extend(std::iter::once(c).nfkc()),
                '\u{2061}'..='\u{2064}' => (),
                '∗' => out.push('*'),
                _ => out.push(c),
            }
        }
        return;
    }
    match kind {
        "mspace" => out.push(' '),
        "msqrt" => out.push_str("√("),
        "mroot" => out.push_str("root("),
        _ => (),
    }
    for (i, child) in node.children().filter(|n| n.is_element()).enumerate() {
        let separator = match (kind, i) {
            ("msub" | "munder" | "msubsup" | "munderover", 1) => "_",
            ("msup" | "mover", 1) | ("msubsup" | "munderover", 2) => "^",
            ("mfrac", 1) => "/",
            ("mroot", 1) => ",",
            ("mtr", 1..) => ", ",
            ("mtable", 1..) => "; ",
            _ => "",
        };
        out.push_str(separator);
        let group = (kind == "mfrac" || separator == "_" || separator == "^")
            && child.children().filter(|n| n.is_element()).nth(1).is_some();
        if group {
            out.push('(')
        }
        append(child, out);
        if group {
            out.push(')')
        }
    }
    if matches!(kind, "msqrt" | "mroot") {
        out.push(')')
    }
}

#[test]
fn scripts_and_fractions_have_textual_boundaries() {
    let heading = super::heading(concat!(
        "<msubsup><mi>D</mi><mi>A</mi><mtext>all</mtext></msubsup>",
        "<mo>=</mo><mfrac><mrow><mi>x</mi><mo>+</mo><mi>y</mi></mrow><mn>2</mn></mfrac>"
    ))
    .unwrap();
    assert!(
        heading.ends_with(r"{D\_A\textasciicircum{}all=(x+y)/2}"),
        "{heading}"
    );
}
