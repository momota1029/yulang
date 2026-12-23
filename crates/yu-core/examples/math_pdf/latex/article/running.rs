//! Optional running heads from the same js-v1 settings as the PDF writer.
use super::super::escape;
use std::{collections::BTreeMap, fmt::Write};

fn label(s: &str) -> Option<String> {
    if s.len() > 2048 || s.chars().any(char::is_control) {
        return None;
    }
    let text = s.replace('\u{a0}', " ");
    Some(escape(&text).ok()?.replace('\u{2003}', r"\quad{}"))
}

pub(super) fn write(out: &mut String, fields: &BTreeMap<&str, &str>, leading: f64) -> Option<()> {
    if !["left_head", "right_head", "left_foot"]
        .iter()
        .any(|k| fields.contains_key(k))
    {
        return Some(());
    }
    let size = |name: &str, default: f64, max: f64| {
        let value = fields
            .get(name)
            .map_or(Some(default), |s| s.parse::<f64>().ok())?;
        (0.0..=max).contains(&value).then_some(value)
    };
    let rule = size("head_rule", 0., 64.)?;
    let sep = size("headsep", 25. * 72. / 72.27, 200.)?;
    // Preserve the measured text origin. Setting headheight alone after
    // geometry would move every line, including those on plain pages.
    let height = leading.max(14.) + rule;
    writeln!(
        out,
        r"\geometry{{headheight={height:.6}bp,headsep={sep:.6}bp}}
\usepackage{{fancyhdr}}
\pagestyle{{fancy}}
\fancyhf{{}}
\renewcommand{{\headrulewidth}}{{{rule:.6}bp}}"
    )
    .unwrap();
    for (key, name) in [
        ("left_head", "fancyhead[L]"),
        ("right_head", "fancyhead[R]"),
        ("left_foot", "fancyfoot[L]"),
    ] {
        if let Some(value) = fields.get(key) {
            writeln!(out, r"\{name}{{\small {}}}", label(value)?).unwrap();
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
