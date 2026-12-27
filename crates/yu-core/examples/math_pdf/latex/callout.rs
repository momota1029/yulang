use super::{Index, Span, take_text};
use std::fmt::Write;
use yu_core::typeset::pdf::mixed::callout::Style;

pub(super) fn open(
    body: &mut String,
    tag: &str,
    spans: &mut &[Span],
    index: &mut Index,
) -> Result<(), String> {
    let style = Style::parse(tag.strip_prefix("begin ").ok_or("expected callout start")?)?;
    let heading = if let Some((first, tail)) = spans.split_first()
        && first.kind == "paragraph"
    {
        *spans = tail;
        take_text(spans, index)?
    } else {
        String::new()
    };
    let (start, tail) = spans.split_first().ok_or("missing callout content")?;
    if start.kind != "statement-end" || start.family != "layout" || start.name != "callout body" {
        return Err("expected callout body".into());
    }
    *spans = tail;
    let rgb = |[r, g, b]: [u8; 3]| format!("{{rgb,255:red,{r};green,{g};blue,{b}}}");
    let fill = rgb(style.fill);
    let stroke = rgb(style.stroke);
    let w = style.weight;
    let corners = if style.radius > 0. {
        format!("arc={}bp", style.radius)
    } else {
        "sharp corners".to_owned()
    };
    writeln!(
        body,
        "\n\\begin{{tcolorbox}}[enhanced,breakable,{corners},boxsep=0pt,"
    )
    .unwrap();
    writeln!(body, "  colback={fill},colframe={stroke},").unwrap();
    let [mut left, top, right, bottom] = style.padding;
    if style.bar {
        left += w;
        writeln!(
            body,
            "  frame hidden,boxrule=0pt,borderline west={{{w}bp}}{{0pt}}{{draw={stroke}}},"
        )
        .unwrap();
    } else {
        writeln!(body, "  boxrule={w}bp,").unwrap();
    }
    write!(
        body,
        "  left={left}bp,right={right}bp,top={top}bp,bottom={bottom}bp"
    )
    .unwrap();
    if !heading.is_empty() {
        write!(body, ",\n  fonttitle=\\bfseries,title={{{heading}}}").unwrap();
    }
    body.push_str("]\n");
    Ok(())
}
