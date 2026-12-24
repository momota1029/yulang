use super::{Index, Span, take_text};
use std::fmt::Write;

pub(super) fn write(
    body: &mut String,
    tag: &str,
    spans: &mut &[Span],
    index: &mut Index,
    active: &mut bool,
) -> Result<(), String> {
    if tag == "end" && *active {
        body.push_str("\\end{algorithmic}\n\\end{algorithm}\n");
        *active = false;
        return Ok(());
    }
    let Some((line, tail)) = spans.split_first() else {
        return Err("missing algorithm text".into());
    };
    if line.kind != "paragraph" {
        return Err("expected algorithm line".into());
    }
    *spans = tail;
    if matches!(tag, "begin" | "numbered") && !*active {
        let Some((caption, rest)) = spans.split_first() else {
            return Err("missing algorithm caption".into());
        };
        if caption.kind != "numbered-caption" || caption.family != "algorithm" {
            return Err("expected algorithm caption".into());
        }
        *spans = rest;
        let title = take_text(spans, index)?;
        let label = index.label(caption.name, "algorithm", "")?;
        let numbering = if tag == "numbered" { "[1]" } else { "" };
        writeln!(body,"\n\\begin{{algorithm}}[H]\n\\caption{{{title}}}{label}\n\\begin{{algorithmic}}{numbering}").unwrap();
        *active = true;
    } else if *active {
        let cmd = match tag {
            "state" => r"\State",
            "free" => r"\Statex",
            "return" => r"\State \Return",
            "ensure" => r"\Ensure",
            "require" => r"\Require",
            _ => return Err("invalid algorithm command".into()),
        };
        let line = take_text(spans, index)?;
        writeln!(body, "  {cmd} {line}").unwrap();
    } else {
        return Err("algorithm command outside a procedure".into());
    }
    Ok(())
}
