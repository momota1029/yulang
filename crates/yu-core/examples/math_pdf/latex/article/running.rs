//! Optional running heads from the same js-v1 settings as the PDF writer.
use super::super::escape;
use std::{collections::BTreeMap, fmt::Write};

pub(super) fn label(s: &str) -> Option<String> {
    if s.len() > 2048 || s.chars().any(char::is_control) {
        return None;
    }
    let text = s.replace('\u{a0}', " ");
    Some(escape(&text).ok()?.replace('\u{2003}', r"\quad{}"))
}

// Footers can point to sections that are not adjacent in the manuscript.
// If the number of pieces and targets disagrees, preserve the text as-is.
fn navigation(text: &str, links: &str) -> Option<String> {
    // Like the native footer, consume a target only for a nonempty
    // caption. The number of em spaces determines the gap, not the
    // number of targets.
    let labels = text.split('\u{2003}');
    let mut names = links.split(',');
    let count = names.clone().count();
    if count > 128 || labels.clone().filter(|part| !part.is_empty()).count() != count {
        return label(text);
    }
    let mut out = String::new();
    for (i, v) in labels.enumerate() {
        if i != 0 {
            out.push_str(r"\quad{}");
        }
        if v.is_empty() {
            continue;
        }
        let name = names.next()?;
        let v = label(v)?;
        if name.is_empty() || name == "-" {
            out.push_str(&v);
        } else {
            let key = super::super::text::label_key(name);
            write!(out, r"\hyperref[{key}]{{{v}}}").unwrap();
        }
    }
    Some(out.replace(r"\quad{}\quad{}", r"\qquad{}"))
}

pub(super) fn write(out: &mut String, fields: &BTreeMap<&str, &str>, leading: f64) -> Option<()> {
    headers(out, fields, leading, None)
}

pub(super) fn headers(
    out: &mut String,
    fields: &BTreeMap<&str, &str>,
    leading: f64,
    native_mag: Option<f64>,
) -> Option<()> {
    if !["left_head", "right_head", "left_foot"]
        .iter()
        .any(|k| fields.contains_key(k))
    {
        if fields.get("folio") == Some(&"none") {
            out.push_str("\\pagestyle{empty}\n");
        }
        return Some(());
    }
    let size = |name: &str, default: f64, max: f64| {
        let value = fields
            .get(name)
            .map_or(Some(default), |s| s.parse::<f64>().ok())?;
        (0.0..=max).contains(&value).then_some(value)
    };
    let native = native_mag.is_some();
    let rule = size("head_rule", 0., 64.)?;
    if !native || fields.get("geometry") == Some(&"true") {
        // Geometry keeps the measured text origin when these lengths
        // change, including on plain pages.
        let sep = size("headsep", 25. * 72. / 72.27, 200.)?;
        let height = leading.max(14.) + rule;
        writeln!(
            out,
            r"\geometry{{headheight={height:.6}bp,headsep={sep:.6}bp}}"
        )
        .unwrap();
    }
    writeln!(
        out,
        r"\usepackage{{fancyhdr}}
\pagestyle{{fancy}}
\fancyhf{{}}"
    )
    .unwrap();
    if let Some(mag) = native_mag {
        // The class magnifies TeX dimensions. Recover the authored point
        // size and let fancyhdr supply its own standard 0.4pt rule.
        let pt = super::native::decimal(rule * 72.27 / (72. * mag));
        if pt != "0.4" {
            writeln!(out, r"\renewcommand{{\headrulewidth}}{{{pt}pt}}").unwrap();
        }
    } else {
        writeln!(out, r"\renewcommand{{\headrulewidth}}{{{rule:.6}bp}}").unwrap();
    }
    for (key, name) in [
        ("left_head", "fancyhead[L]"),
        ("right_head", "fancyhead[R]"),
        ("left_foot", "fancyfoot[L]"),
    ] {
        if let Some(value) = fields.get(key) {
            let lecture = native && fields.get("custom") == Some(&"true");
            let item = if let ("left_foot", Some(links)) = (key, fields.get("links")) {
                navigation(value, links)?
            } else {
                label(value)?
            };
            let style = match key {
                "left_head" if lecture => r"\sffamily\gtfamily ",
                _ if lecture => r"\gtfamily ",
                _ => "",
            };
            let normal = match key {
                "left_head" => fields.get("left_normal"),
                "right_head" => fields.get("right_normal"),
                _ => None,
            };
            let size = if normal == Some(&"true") {
                ""
            } else {
                r"\small "
            };
            writeln!(out, r"\{name}{{{size}{style}{item}}}").unwrap();
        }
    }
    match fields.get("folio").copied() {
        Some("right") => out.push_str("\\fancyfoot[R]{\\thepage}\n"),
        Some("none") => (),
        _ => out.push_str("\\fancyfoot[C]{\\thepage}\n"),
    }
    Some(())
}

#[test]
fn linked_footer_escapes_the_text_and_keys() {
    assert_eq!(
        navigation("A&B\u{2003}\u{2003}二", "sec_a,sec_b").unwrap(),
        r"\hyperref[sec_a]{A\&B}\qquad{}\hyperref[sec_b]{二}"
    );
    assert_eq!(navigation("A&B", "sec_a,sec_b").unwrap(), r"A\&B");
    assert_eq!(
        navigation("導入\u{2003}図表\u{2003}\u{2003}文献", "sec:intro,-,refs").unwrap(),
        r"\hyperref[sec:intro]{導入}\quad{}図表\qquad{}\hyperref[refs]{文献}"
    );
    assert_eq!(navigation("A\u{2003}B", "one").unwrap(), r"A\quad{}B");
    assert!(!navigation("X", r"]\input{x}").unwrap().contains(r"\input"));
}

#[test]
fn class_headers_match_the_magnification_without_loading_geometry() {
    let mut fields = BTreeMap::from([("right_head", "右"), ("head_rule", "0.436363636")]);
    let mut head = String::new();
    headers(&mut head, &fields, 17.45, Some(1.095)).unwrap();
    assert!(head.contains(r"\fancyhead[R]{\small 右}"));
    fields.insert("right_normal", "true");
    fields.insert("left_head", "左");
    let mut mixed = String::new();
    headers(&mut mixed, &fields, 17.45, Some(1.095)).unwrap();
    assert!(mixed.contains(r"\fancyhead[R]{右}"));
    assert!(mixed.contains(r"\fancyhead[L]{\small 左}"));
    assert!(!head.contains("geometry") && !head.contains("headrulewidth"));
    fields.insert("head_rule", "0.65454545");
    head.clear();
    headers(&mut head, &fields, 17.45, Some(1.095)).unwrap();
    assert!(head.contains(r"\renewcommand{\headrulewidth}{0.6pt}"));
}

#[test]
fn running_heads_are_text_even_if_the_manuscript_contains_tex() {
    let mut fields = BTreeMap::from([
        ("left_head", "a\u{a0}&\u{a0}b"),
        ("right_head", r"#\input{x}"),
        ("left_foot", "entry\u{2003}item"),
        ("head_rule", "0.3985"),
        ("folio", "right"),
    ]);
    let mut out = String::new();
    write(&mut out, &fields, 13.5).unwrap();
    assert!(out.contains(r"\fancyhead[L]{\small a \& b}"));
    assert!(out.contains(r"\fancyfoot[L]{\small entry\quad{}item}"));
    assert!(out.contains(r"\renewcommand{\headrulewidth}{0.398500bp}"));
    assert!(out.contains(r"\fancyfoot[R]{\thepage}"));
    assert!(!out.contains(r"\input{"));
    fields.insert("head_rule", "NaN");
    assert!(write(&mut String::new(), &fields, 13.5).is_none());
}
