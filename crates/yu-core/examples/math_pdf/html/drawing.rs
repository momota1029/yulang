//! SVG text keeps the document's body family and remains selectable.
//! Paths only contain geometry from the common checked drawing reader.
use super::super::panels::drawing::{Align, Drawing, Part};
use std::fmt::Write;

pub(super) fn write(
    out: &mut String,
    spec: &str,
    site: &str,
    style: &str,
    font: &str,
) -> Result<(), String> {
    let drawing = Drawing::read(spec, 1_000_000, |label, _| {
        let cost = label.text.chars().count();
        Ok((label, cost))
    })?;
    let w = drawing.w;
    let h = drawing.h;
    write!(out,
        "<svg{site} style='{style};font-family:{font};width:{}em' viewBox='0 0 {w} {h}' stroke-linejoin='round'>",
        f64::from(w) / 1000.
    ).unwrap();
    let ink = |[r, g, b]: [u8; 3]| format!("#{r:02x}{g:02x}{b:02x}");
    for part in drawing.parts {
        match part {
            Part::Path(path) => {
                let fill = path.fill.map_or_else(|| "none".into(), ink);
                write!(out, "<path d='{path}' fill='{fill}'").unwrap();
                if path.width != 0 {
                    write!(
                        out,
                        " stroke='{}' stroke-width='{}'",
                        ink(path.ink),
                        path.width
                    )
                    .unwrap();
                    if let Some([dash, gap]) = path.dash {
                        write!(out, " stroke-dasharray='{dash} {gap}'").unwrap();
                    }
                }
                out.push_str("/>");
            }
            Part::Label(label) => {
                let [x, y] = label.at;
                let anchor = match label.align {
                    Align::Start => "start",
                    Align::Center => "middle",
                    Align::End => "end",
                };
                write!(out, "<text x='{x}' y='{y}' fill='{}' font-size='{}' text-anchor='{anchor}' dominant-baseline='central' style='white-space:pre'>{}</text>",
                    ink(label.color), label.size, super::escape(label.text)).unwrap();
            }
        }
    }
    out.push_str("</svg>");
    Ok(())
}

#[test]
fn drawing_emits_checked_geometry_and_escapes_label_content() {
    let spec = concat!(
        "12000 8000\tP 40 1 20 255 36 125 50 120 90 ",
        "M 60 60 C 150 75 100 200 9000 800 Z",
        "\tT 6000 4000 1100 14 114 100 center 図 <a> & 説明"
    );
    let mut out = String::new();
    write(
        &mut out,
        spec,
        " data-source='3:8'",
        "font-size:10pt",
        "serif",
    )
    .unwrap();
    assert!(out.starts_with("<svg data-source='3:8'"));
    assert!(out.contains("width:12em' viewBox='0 0 12000 8000'"));
    assert!(out.contains("d='M60 60C150 75 100 200 9000 800Z' fill='#247d32' stroke='#0114ff' stroke-width='40' stroke-dasharray='120 90'"));
    assert!(out.contains("font-size='1100' text-anchor='middle'"));
    assert!(out.ends_with("図 &lt;a&gt; &amp; 説明</text></svg>"));
}
