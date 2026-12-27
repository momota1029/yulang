//! SVG text keeps the document's body family and remains selectable.
//! Paths only contain geometry from the common checked drawing reader.
use super::super::panels::drawing::{Align, Drawing, Label, Part, SvgNumber};
use std::fmt::Write;

pub(super) const LIMIT: usize = 1_000_000;

pub(super) fn write(
    out: &mut String,
    spec: &str,
    site: &str,
    style: &str,
    font: &str,
) -> Result<(), String> {
    let drawing = read(spec, LIMIT)?;
    open(out, &drawing, site, style, font);
    parts(out, drawing);
    out.push_str("</svg>");
    Ok(())
}

pub(super) fn read(spec: &str, limit: usize) -> Result<Drawing<Label<'_>>, String> {
    Drawing::read(spec, limit, |label, _| {
        let cost = label.text.chars().count();
        Ok((label, cost))
    })
}

pub(super) fn open(
    out: &mut String,
    drawing: &Drawing<Label<'_>>,
    site: &str,
    style: &str,
    font: &str,
) {
    let w = SvgNumber(drawing.w);
    let h = SvgNumber(drawing.h);
    write!(out,
        "<svg{site} style='{style};font-family:{font};width:{}em' viewBox='0 0 {w} {h}' stroke-linejoin='round'>",
        SvgNumber(drawing.w / 1000.)
    ).unwrap();
}

pub(super) fn parts(out: &mut String, drawing: Drawing<Label<'_>>) {
    let ink = |[r, g, b]: [u8; 3]| format!("#{r:02x}{g:02x}{b:02x}");
    for part in drawing.parts {
        match part {
            Part::Path(path) => {
                let fill = path.fill.map_or_else(|| "none".into(), ink);
                write!(out, "<path d='{path}' fill='{fill}'").unwrap();
                if path.width != 0. {
                    write!(
                        out,
                        " stroke='{}' stroke-width='{}'",
                        ink(path.ink),
                        SvgNumber(path.width)
                    )
                    .unwrap();
                    if let Some(pattern) = path.dash {
                        let [dash, gap] = pattern.map(SvgNumber);
                        write!(out, " stroke-dasharray='{dash} {gap}'").unwrap();
                    }
                }
                out.push_str("/>");
            }
            Part::Label(label) => {
                let [x, y] = label.at.map(SvgNumber);
                let anchor = match label.align {
                    Align::Start => "start",
                    Align::Center => "middle",
                    Align::End => "end",
                };
                out.push_str("<text");
                if label.turn != 0. {
                    write!(
                        out,
                        " transform='rotate({} {x} {y})'",
                        SvgNumber(label.turn)
                    )
                    .unwrap();
                }
                write!(out, " x='{x}' y='{y}' fill='{}' font-size='{}' text-anchor='{anchor}' dominant-baseline='central' style='white-space:pre'>{}</text>",
                    ink(label.color), SvgNumber(label.size), super::escape(label.text)).unwrap();
            }
        }
    }
}

#[test]
fn clockwise_label_turn_preserves_the_svg_anchor() {
    let mut out = String::new();
    write(
        &mut out,
        "4000 8000\tTt -90 700 4000 950 0 0 0 center Axis",
        "",
        "",
        "serif",
    )
    .unwrap();
    assert!(out.contains("transform='rotate(-90 700 4000)' x='700' y='4000'"));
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

#[test]
fn drawing_svg_keeps_fractional_viewbox_stroke_curve_and_text() {
    let spec = concat!(
        "12000.25 8000.75\tP 0.125 1 20 255 -1 -1 -1 0.5 0.25 ",
        "M 60.25 60.125 C 150.5 75 100 200.75 9000 800.01",
        "\tT 6000.1 4000.25 1100.125 14 114 100 center 図"
    );
    let mut out = String::new();
    write(&mut out, spec, "", "font-size:10pt", "serif").unwrap();
    assert!(out.contains("width:12.00025em' viewBox='0 0 12000.25 8000.75'"));
    assert!(out.contains("d='M60.25 60.125C150.5 75 100 200.75 9000 800.01'"));
    assert!(out.contains("stroke-width='0.125' stroke-dasharray='0.5 0.25'"));
    assert!(out.contains("<text x='6000.1' y='4000.25' fill='#0e7264' font-size='1100.125'"));
}
