//! Linear text for native browser selection. Keep the outline and the
//! accessible MathML intact. This is a reading of the expression, not
//! a serialization of the author's source.
use roxmltree::Node;
use unicode_segmentation::UnicodeSegmentation;

pub(super) fn label(math: &str, up: u32, down: u32) -> Result<String, String> {
    let accessible = super::accessible_math(math);
    let xml = format!("<math>{accessible}</math>");
    let doc = roxmltree::Document::parse(&xml).map_err(|e| e.to_string())?;
    let text = linear(doc.root_element());
    let n = text.graphemes(true).count();
    if n == 0 {
        return Ok(String::new());
    }
    // Match the selectable line to the ink, including deep fractions.
    // For ordinary letters the default monospace selection is sufficient.
    let delta = 0.32 + (f64::from(down) - f64::from(up)) / 2000.;
    let height = (f64::from(up) + f64::from(down)) / 1000.;
    let mut style = format!("--n:{n}");
    if delta.abs() > 0.12 {
        style.push_str(&format!(";--dy:{delta:.3}em"));
    }
    if height > 1.12 {
        style.push_str(&format!(";--sy:{:.3}", height / 1.11));
    }
    Ok(format!(
        "<span class='yu-text' aria-hidden='true' style='{style}'><span>{}</span></span>",
        super::escape(&text)
    ))
}

fn argument(s: &str) -> String {
    if s.chars().count() == 1 || s.chars().all(|c| c.is_ascii_digit()) {
        s.to_owned()
    } else {
        format!("({s})")
    }
}

fn script(value: &str, high: bool) -> String {
    if high && matches!(value, "′" | "″" | "‴" | "°" | "⁗") {
        return value.to_owned();
    }
    let (plain, raised) = if high {
        ("0123456789+-−=()in", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁻⁼⁽⁾ⁱⁿ")
    } else {
        (
            "0123456789+-−=()aehijklmnoprstuvx",
            "₀₁₂₃₄₅₆₇₈₉₊₋₋₌₍₎ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ",
        )
    };
    let small = value
        .chars()
        .map(|c| {
            raised
                .chars()
                .nth(plain.find(c).map(|i| plain[..i].chars().count())?)
        })
        .collect::<Option<String>>();
    small.unwrap_or_else(|| format!("{}{}", if high { '^' } else { '_' }, argument(value)))
}

fn accent(base: &str, mark: &str) -> String {
    let (name, combining) = match mark {
        "‾" | "¯" | "̅" => ("overline", '\u{305}'),
        "ˆ" | "^" | "̂" => ("hat", '\u{302}'),
        "˜" | "~" | "̃" => ("tilde", '\u{303}'),
        "→" | "⃗" => ("vec", '\u{20d7}'),
        "˙" | "̇" => ("dot", '\u{307}'),
        "¨" | "̈" => ("ddot", '\u{308}'),
        "\u{30c}" => ("check", '\u{30c}'),
        "\u{301}" => ("acute", '\u{301}'),
        "\u{300}" => ("grave", '\u{300}'),
        "\u{20db}" => ("dddot", '\u{20db}'),
        "\u{20dc}" => ("ddddot", '\u{20dc}'),
        "\u{306}" => ("breve", '\u{306}'),
        "\u{30a}" => ("ring", '\u{30a}'),
        _ => return format!("overset({mark},{base})"),
    };
    if base.chars().count() == 1 {
        format!("{base}{combining}")
    } else {
        format!("{name}({base})")
    }
}

fn linear(node: Node<'_, '_>) -> String {
    if node.is_text() {
        return node.text().unwrap_or("").to_string();
    }
    let parts = node
        .children()
        .filter(|c| c.is_element() || c.is_text())
        .map(linear)
        .collect::<Vec<_>>();
    match (node.tag_name().name(), parts.as_slice()) {
        ("mspace", _) if node.attribute("width").is_some_and(|w| w.starts_with('-')) => {
            String::new()
        }
        ("mspace", _) => " ".into(),
        ("mfrac", [n, d]) if node.attribute("linethickness") == Some("0") => {
            format!("binom({n},{d})")
        }
        ("mfrac", [n, d]) => format!("{}/{}", argument(n), argument(d)),
        ("msqrt", _) => format!("√{}", argument(&parts.concat())),
        ("mroot", [radicand, index]) => format!("root({index},{radicand})"),
        ("mover", [base, a]) if node.attribute("accent") == Some("true") => accent(base, a),
        ("munder", [base, a]) if node.attribute("accentunder") == Some("true") => {
            format!("underset({a},{base})")
        }
        ("msup" | "mover", [base, a]) => format!("{base}{}", script(a, true)),
        ("msub" | "munder", [base, a]) => format!("{base}{}", script(a, false)),
        ("msubsup" | "munderover", [base, a, b]) => {
            format!("{base}{}{}", script(a, false), script(b, true))
        }
        ("mtr", _) => parts.join(", "),
        ("mtable", _) => parts.join("; "),
        ("mphantom", _) => String::new(),
        _ => parts.concat(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fraction_and_script_grouping_survives_selection() {
        let xml = "<mrow><msup><msub><mi>X</mi><mn>1</mn></msub><mn>2</mn></msup><mo>=</mo><mfrac><mi>n</mi><mrow><mi>n</mi><mo>+</mo><mn>1</mn></mrow></mfrac></mrow>";
        assert!(
            label(xml, 1200, 900)
                .unwrap()
                .ends_with(">X₁²=n/(n+1)</span></span>")
        );
        assert_eq!(script("−12", true), "⁻¹²");
        assert_eq!(script("i,j", false), "_(i,j)");
        assert_eq!(script("in", true), "ⁱⁿ");
    }

    #[test]
    fn labels_are_html_text_even_when_literals_look_like_tags() {
        let html = label("<mtext>&lt;/span&gt;&amp;</mtext>", 750, 250).unwrap();
        assert!(html.ends_with(">&lt;/span&gt;&amp;</span></span>"));
        assert!(label("<mrow/>", 0, 0).unwrap().is_empty());
        assert!(
            label("<mover accent='true'><mi>F</mi><mo>‾</mo></mover>", 980, 0)
                .unwrap()
                .contains("--n:1;")
        );
    }
}
