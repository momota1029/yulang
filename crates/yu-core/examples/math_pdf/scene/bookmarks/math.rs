//! A single text spelling for a formula in a PDF bookmark, before
//! encoding it for a native PDF string or a LaTeX argument.
use unicode_normalization::UnicodeNormalization;

pub(crate) fn plain(node: roxmltree::Node<'_, '_>) -> String {
    let mut plain = String::new();
    append(node, &mut plain);
    plain
}

pub(super) fn read(xml: &str) -> Result<String, &'static str> {
    let wrapped = format!("<formula>{xml}</formula>");
    let doc = roxmltree::Document::parse(&wrapped).map_err(|_| "invalid MathML in bookmark")?;
    let root = doc.root_element();
    if root.descendants().any(|n| n.ancestors().nth(128).is_some()) {
        return Err("bookmark formula is too deep");
    }
    Ok(plain(root))
}

fn append(node: roxmltree::Node<'_, '_>, out: &mut String) {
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
fn a_script_is_plain_text_in_a_native_outline() {
    assert_eq!(
        read("<msub><mi>𝑑</mi><mi>i</mi></msub><mo>&amp;</mo><mi>𝛥</mi>").unwrap(),
        "d_i&Δ"
    );
    assert!(read(&"<mi>".repeat(144)).is_err());
    assert!(
        read(&format!(
            "{}{}",
            "<mrow>".repeat(160),
            "</mrow>".repeat(160)
        ))
        .is_err()
    );
}
