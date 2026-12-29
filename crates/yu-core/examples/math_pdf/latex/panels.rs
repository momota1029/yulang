//! Emit editable vector paths and table cells from the same checked panel
//! records as the PDF and HTML renderers. No source text is a TikZ option.
use super::super::panels::{
    Sketch,
    drawing::{Align, Drawing, Ink, Part, Path, Segment},
    grid,
};
use std::fmt::{self, Write};

// A plain TeX rule is an editable rectangle at a fixed two-point
// design. A centered TikZ float would add line boxes around it.
pub(super) fn hrule(data: &str) -> Result<String, String> {
    horizontal_rule(data, 1., None)
}

pub(super) fn horizontal_rule(data: &str, mag: f32, line: Option<f32>) -> Result<String, String> {
    use Segment::{Close, Line, Move};
    let drawing = Drawing::<()>::read(data, 32, |_, _| Err("label inside horizontal rule".into()))?;
    let (w, h) = (drawing.w, drawing.h);
    let [Part::Path(p)] = drawing.parts.as_slice() else {
        return Err("expected a single horizontal rule".into());
    };
    let [Move(a), Line(b), Line(c), Line(d), Close] = p.segments.as_slice() else {
        return Err("invalid rule outline".into());
    };
    if p.width != 0.
        || *a != [0., 0.]
        || *b != [w, 0.]
        || *c != [w, h]
        || *d != [0., h]
        || !(0.000001..=7_200_000.).contains(&w)
        || !(0.000001..=7_200_000.).contains(&h)
    {
        return Err("invalid rule dimensions".into());
    }
    let [r, g, b] = p.fill.ok_or("unfilled rule")?;
    let width = w as f64 / (500. * f64::from(mag));
    let height = h as f64 / (500. * f64::from(mag));
    let rule = if line.is_some_and(|v| (f64::from(v) - width).abs() < 0.01) {
        format!(r"\hrule height {height:.6}bp")
    } else {
        format!(r"\hrule width {width:.6}bp height {height:.6}bp")
    };
    Ok(if [r, g, b] == [0; 3] {
        format!("\n\\par{rule}\n")
    } else {
        format!("\n\\par{{\\color[RGB]{{{r},{g},{b}}}{rule}}}\n")
    })
}

pub(super) fn render(kind: &str, data: &str) -> Result<String, String> {
    render_with_unit(kind, data, None)
}

pub(super) fn render_article(kind: &str, data: &str, unit: f64) -> Result<String, String> {
    render_panel(kind, data, None, Some(unit))
}

// A full-page overlay, like the theme's background, uses physical units.
// A smaller drawing in a full-page panel keeps its normal centered fit.
pub(super) fn covers_sheet(data: &str, unit: u16, w: u16, h: u16) -> bool {
    let mut terms = data.split_ascii_whitespace();
    [w, h].into_iter().all(|dim| {
        let Some(n) = terms.next().and_then(|v| v.parse::<f64>().ok()) else {
            return false;
        };
        let clearance = f64::from(dim) - n * f64::from(unit) / 1000.;
        (0.0..=0.02).contains(&clearance)
    })
}

// A full-slide drawing with a physical unit is anchored to the top left.
// Fitting it to the text width would also move progress bars and rules.
pub(super) fn render_with_unit(
    kind: &str,
    data: &str,
    unit: Option<u16>,
) -> Result<String, String> {
    render_panel(kind, data, unit, None)
}

fn render_panel(
    kind: &str,
    data: &str,
    slide: Option<u16>,
    article: Option<f64>,
) -> Result<String, String> {
    // graphicx measures the contents once. Keep small panels at their
    // natural size and shrink wide ones to the current column or float.
    let mut out = String::new();
    if slide.is_none() {
        out.push_str("\\resizebox{\\ifdim\\width>\\linewidth\\linewidth\\else\\width\\fi}{!}{%\n");
        if let Some(size) = article {
            // TeX takes 1em from the selected face's quad, which is not
            // necessarily the font size. Use the physical design unit for
            // geometry and leave the font selection local to the labels.
            writeln!(
                out,
                "\\fontsize{{{size:.5}bp}}{{{:.5}bp}}\\selectfont",
                1.2 * size
            )
            .unwrap();
        }
    }
    match kind {
        "grid" => table(&mut out, data)?,
        "sketch" => {
            let sketch = Sketch::read(data)?;
            picture(&mut out, sketch.w.into(), sketch.h.into(), article);
            writeln!(
                out,
                "\\draw[line width={}]",
                length(sketch.stroke.into(), article)
            )
            .unwrap();
            for [x, y, u, v] in sketch.lines {
                let start = Point([x.into(), y.into()]);
                let end = Point([u.into(), v.into()]);
                writeln!(out, "  {start} -- {end}").unwrap();
            }
            out.push_str(";\n\\end{tikzpicture}");
        }
        "drawing" => {
            let drawing = Drawing::read(data, 1_000_000, |label, _| {
                let cost = label.text.chars().count();
                Ok((label, cost))
            })?;
            picture(
                &mut out,
                drawing.w,
                drawing.h,
                article.or_else(|| slide.map(f64::from)),
            );
            for part in drawing.parts {
                match part {
                    Part::Path(path) => draw(&mut out, path, article),
                    Part::Label(label) => {
                        let anchor = match label.align {
                            Align::Start => "west",
                            Align::Center => "center",
                            Align::End => "east",
                        };
                        write!(out, "\\node[anchor={anchor},").unwrap();
                        if label.turn != 0. {
                            // The inverted y basis affects placement, not
                            // the direction of positive TikZ rotations.
                            write!(out, "rotate={},", -label.turn).unwrap();
                        }
                        writeln!(
                            out,
                            "inner sep=0pt,outer sep=0pt,scale={},text={}] at {} {{{}}};",
                            em(label.size),
                            color(label.color),
                            Point(label.at),
                            super::escape(label.text)?
                        )
                        .unwrap();
                    }
                }
            }
            out.push_str("\\end{tikzpicture}");
        }
        _ => return Err("unknown LaTeX panel kind".into()),
    }
    if slide.is_none() {
        out.push_str("%\n}");
    }
    Ok(out)
}

fn table(out: &mut String, data: &str) -> Result<(), String> {
    let rows = grid(data)?;
    writeln!(
        out,
        "\\begin{{tabular}}{{*{{{}}}{{c}}}}\\toprule",
        rows[0].len()
    )
    .unwrap();
    for (i, row) in rows.iter().enumerate() {
        if i == 1 {
            out.push_str("\\midrule\n");
        }
        for (j, cell) in row.iter().enumerate() {
            if j > 0 {
                out.push_str(" & ");
            }
            // A leading '[' in the next row must not become an optional
            // length argument to the preceding row terminator.
            write!(out, "{{{}}}", super::escape(cell)?).unwrap();
        }
        out.push_str(" \\\\\n");
    }
    out.push_str("\\bottomrule\n\\end{tabular}");
    Ok(())
}

// A downward y basis affects coordinates, leaving node text upright.
// Include the declared extent even when all the ink is near the centre.
fn picture(out: &mut String, w: f64, h: f64, unit: Option<f64>) {
    let unit = length(1000., unit);
    writeln!(
        out,
        r"\begin{{tikzpicture}}[x={unit},y=-{unit},line join=round]"
    )
    .unwrap();
    writeln!(out, "\\path (0,0) rectangle {};", Point([w, h])).unwrap();
}

fn length(value: f64, unit: Option<f64>) -> String {
    match unit {
        Some(bp) => format!("{}bp", em(value * bp)),
        None => format!("{}em", em(value)),
    }
}

fn draw(out: &mut String, path: Path, unit: Option<f64>) {
    out.push_str("\\path[");
    if path.width > 0. {
        write!(
            out,
            "draw={},line width={}",
            color(path.ink),
            length(path.width, unit)
        )
        .unwrap();
        if let Some([on, off]) = path.dash {
            write!(
                out,
                ",dash pattern=on {} off {}",
                length(on, unit),
                length(off, unit)
            )
            .unwrap();
        }
    }
    if let Some(fill) = path.fill {
        if path.width > 0. {
            out.push(',');
        }
        write!(out, "fill={}", color(fill)).unwrap();
    }
    out.push(']');
    for segment in path.segments {
        match segment {
            Segment::Move(p) => write!(out, "\n  {}", Point(p)).unwrap(),
            Segment::Line(p) => write!(out, "\n  -- {}", Point(p)).unwrap(),
            Segment::Cubic(a, b, end) => {
                write!(
                    out,
                    "\n  .. controls {} and {} .. {}",
                    Point(a),
                    Point(b),
                    Point(end)
                )
                .unwrap();
            }
            Segment::Close => out.push_str(" -- cycle"),
        }
    }
    out.push_str(";\n");
}

fn color([r, g, b]: Ink) -> String {
    format!("{{rgb,255:red,{r};green,{g};blue,{b}}}")
}

// Input units are thousandths of an em. Suppress residuals from rotations
// far below TeX's scaled point instead of emitting hundreds of decimal places.
fn em(value: f64) -> f64 {
    (value * 100_000.).round() / 100_000_000.
}

struct Point([f64; 2]);
impl fmt::Display for Point {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [x, y] = self.0;
        write!(f, "({},{})", em(x), em(y))
    }
}

#[cfg(test)]
mod tests {
    use super::render;

    #[test]
    fn bare_rules_keep_their_own_measure_and_color() {
        let data = "10000 200\tP 0 0 0 0 42 53 60 0 0 M 0 0 L 10000 0 L 10000 200 L 0 200 Z";
        let s = super::hrule(data).unwrap();
        assert!(s.contains(r"\color[RGB]{42,53,60}\hrule width 20.000000bp height 0.400000bp"));
        assert!(super::hrule(&data.replace("L 0 200", "L 0 100")).is_err());
        assert!(super::hrule(&data.replace("10000", "8000000")).is_err());
        assert!(
            super::hrule(&data.replace("42 53 60", "0 0 0"))
                .unwrap()
                .contains(r"\par\hrule")
        );
    }

    #[test]
    fn article_coordinates_strokes_and_dashes_use_the_same_design_size() {
        let data = "18000 9000\tP 65 1 20 255 221 242 239 160 100 M 100 100 L 350 200";
        let tex = super::render_article("drawing", data, 11.).unwrap();
        assert!(tex.contains(r"\begin{tikzpicture}[x=11bp,y=-11bp,"));
        assert!(tex.contains("line width=0.715bp,dash pattern=on 1.76bp off 1.1bp"));
        assert!(tex.contains("rectangle (18,9)"));
        assert!(tex.contains(r"\linewidth"));
        assert!(!tex.contains("em,"));
        let relative = render("drawing", data).unwrap();
        assert!(relative.contains("x=1em,y=-1em,"));
        assert!(relative.contains("line width=0.065em"));
        let slide = super::render_with_unit("drawing", data, Some(10)).unwrap();
        assert!(slide.contains("x=10bp,y=-10bp,"));
        assert!(!slide.contains(r"\resizebox"));
    }

    #[test]
    fn text_turn_uses_tikz_orientation_and_escapes_the_caption() {
        let data = "12000 9000\tTt -90 750 4500 950 0 0 0 center X&Y";
        let tex = super::render_article("drawing", data, 11.).unwrap();
        assert!(tex.contains(r"\fontsize{11.00000bp}"));
        assert!(tex.contains(r"\node[anchor=center,rotate=90,"));
        assert!(tex.contains(r"at (0.75,4.5) {X\&Y}"));
        assert!(render("drawing", &data.replace("-90", "NaN")).is_err());
    }

    #[test]
    fn path_order_geometry_and_label_anchors_survive_export() {
        let data = concat!(
            "38000.25 9200\tP 65 1 20 255 221 242 239 160 100 ",
            "M 100 100 L 350 200 C 600 400 700 200 800 300 Z M 2200 100 L 2200 900",
            "\tT 2400 910 850 42 63 91 start 8 m",
            "\tP 0 0 0 0 173 67 32 0 0 M 100 0 L 200 0 L 150 100 Z",
            "\tT 5000 7000 900 0 101 113 end 岸",
        );
        let tex = render("drawing", data).unwrap();
        assert!(tex.contains(r"\linewidth"));
        assert!(tex.contains(r"\path (0,0) rectangle (38.00025,9.2);"));
        assert!(tex.contains("line width=0.065em,dash pattern=on 0.16em off 0.1em"));
        assert!(
            tex.contains(".. controls (0.6,0.4) and (0.7,0.2) .. (0.8,0.3) -- cycle\n  (2.2,0.1)")
        );
        let first = tex.find(r"\node[anchor=west").unwrap();
        let fill = tex
            .find(r"\path[fill={rgb,255:red,173;green,67;blue,32}]")
            .unwrap();
        let last = tex.find(r"\node[anchor=east").unwrap();
        assert!(first < fill && fill < last);
        assert!(tex.contains("scale=0.85,text={rgb,255:red,42;green,63;blue,91}"));
    }

    #[test]
    fn plain_text_is_escaped_in_both_panels() {
        let text = r"A&B_5% #1 \input{x}";
        let label = render(
            "drawing",
            &format!("6000 4000\tT 3000 2000 900 0 0 0 center {text}"),
        )
        .unwrap();
        let table = render("grid", &format!("2 題\t{text}\t[1]\t{text}\t[2]\t")).unwrap();
        for tex in [&label, &table] {
            assert!(!tex.contains(r"\input"));
            assert!(tex.contains(r"\&") && tex.contains(r"\%"));
        }
        assert!(table.contains(r"\begin{tabular}{*{2}{c}}"));
        assert!(table.contains("{[2]} & {} \\\\\n\\bottomrule"));
        assert_eq!(table.matches(r"\midrule").count(), 1);
    }

    #[test]
    fn sketches_have_checked_segments_and_errors_are_reported() {
        let tex = render("sketch", "5000 3200 52 35 2600 3200 200 290 400 1230 2850").unwrap();
        assert!(tex.contains("line width=0.052em"));
        assert!(tex.contains("(0.035,2.6) -- (3.2,0.2)\n  (0.29,0.4) -- (1.23,2.85)"));
        for (kind, bad) in [
            ("grid", "2 header\trow\textra"),
            ("sketch", "2 2 1 0 0 2 2"),
            ("drawing", "300 220\tT NaN 120 1 2 3 4 center bad"),
            ("drawing", "300 220\tT 2 4 5 1 2 3 center] bad"),
            ("drawing", "300 220\tP 4 2 3 4 -1 -1 -1 0 0 M 2 2 L 4 4;"),
            ("other", ""),
        ] {
            assert!(render(kind, bad).is_err(), "{bad:?}");
        }
    }
}
