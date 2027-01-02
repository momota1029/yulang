//! TikZ export of TeX-imported diagrams. Layout supplies checked numeric
//! geometry. Node bodies come from ordinary, editable inline spans.
use super::{Index, Span, Tex, imported_table::signal, take_text};
use std::fmt::Write;
use yu_core::typeset::pdf::mixed::japanese::imported::{self, Node, Path, Pen, Position, Tip};

type Point = [f32; 2];

pub(super) fn render(
    spec: &str,
    spans: &mut &[Span],
    index: &mut Index,
    (em, leading): (f32, f32),
) -> Tex {
    let mut specs = Vec::new();
    let mut labels = Vec::new();
    loop {
        let (marker, rest) = spans
            .split_first()
            .ok_or("missing end of imported diagram")?;
        let name = signal(marker).ok_or("missing diagram node")?;
        *spans = rest;
        if name == "endgraph" {
            break;
        }
        specs.push(name.strip_prefix("node ").ok_or("missing diagram node")?);
        let mut lines = Vec::new();
        while let Some((line, rest)) = spans.split_first() {
            if line.kind != "paragraph" {
                break;
            }
            *spans = rest;
            lines.push(take_text(spans, index)?);
        }
        labels.push(lines);
    }
    let class_mag = index.metrics.and_then(|m| m.native_mag);
    let mag = class_mag.unwrap_or(1.);
    let (paths, nodes) = imported::diagram_at_magnification(spec, &specs, mag)?;
    let mut text = Vec::new();
    for (node, lines) in nodes.iter().zip(labels) {
        if node.lines.len() != lines.len() {
            return Err("edited diagram node has a different number of lines".into());
        }
        let mut label = String::new();
        for (i, (line, (size, skip))) in lines.iter().zip(&node.lines).enumerate() {
            if i > 0 {
                write!(label, r"\\[{skip:.4}bp]").unwrap();
            }
            // Class declarations select the actual NFSS math sizes.
            // Re-selecting even the nominal body font in bp can change
            // the script fonts and therefore the height of a fraction.
            let line = line.trim();
            if class_mag.is_some()
                && let Some(name) = super::article::size_command(*size)
            {
                if *size == 10 || line.starts_with(&format!("{{\\{name} ")) {
                    label.push_str(line);
                } else {
                    write!(label, "{{\\{name} {line}}}").unwrap();
                }
                continue;
            }
            let (font, _) = imported::dimensions(*size, em, leading);
            write!(
                label,
                r"{{\linespread{{1}}\fontsize{{{font:.5}bp}}{{{leading:.5}bp}}\selectfont {}}}",
                line
            )
            .unwrap();
        }
        text.push(label);
    }
    // Ordinary sketches can use TikZ's own axes. A fixed canvas or
    // labels have a physical origin and attachment points in PDF bp.
    let ordinary = nodes.is_empty()
        && paths.iter().all(|path| {
            matches!(
                path,
                Path::Trace(_, _, 0., _, _)
                    | Path::Segment(_, _, false, _)
                    | Path::Panel(..)
                    | Path::Circle(..)
                    | Path::Oval(..)
                    | Path::Plot(..)
                    | Path::Quadratic(..)
                    | Path::Cubic(_, _, _, _, 0., _)
            )
        });
    let mut out = if ordinary {
        String::from("\\begin{tikzpicture}\n")
    } else {
        // tikz-cd sets the picture baseline at the matrix centre except
        // for a single row, whose nodes share a common text baseline.
        let mut out = String::from("\\begin{tikzpicture}[x=1bp,y=-1bp");
        if nodes
            .iter()
            .any(|node| matches!(node.pos, Position::Matrix(r, ..) if r > 0))
        {
            out.push_str(",baseline=0pt");
        } else if let Some(i) = nodes
            .iter()
            .position(|node| matches!(node.pos, Position::Matrix(..)))
        {
            write!(out, ",baseline=(yn{i}.base)").unwrap();
        }
        out.push_str("]\n");
        out
    };
    let coordinate = |p| if ordinary { cm_point(p, mag) } else { point(p) };
    for path in &paths {
        shape(&mut out, path, coordinate);
    }
    matrix(&mut out, &nodes, &text)?;
    for (i, node) in nodes.iter().enumerate() {
        let position = match node.pos {
            Position::Baseline(p) => format!("[anchor=base west] at {}", point(p)),
            Position::At(p, x) => format!(
                "[anchor={}] at {}",
                if x > 0. {
                    "west"
                } else if x < 0. {
                    "east"
                } else {
                    "center"
                },
                point(p)
            ),
            Position::Pin(p, [x, y], angle) => {
                let anchor = match (x as i8, y as i8) {
                    (-1, -1) => "south east",
                    (-1, 0) => "east",
                    (-1, 1) => "north east",
                    (0, -1) => "south",
                    (0, 1) => "north",
                    (1, -1) => "south west",
                    (1, 0) => "west",
                    (1, 1) => "north west",
                    _ => "center",
                };
                format!(
                    "[anchor={anchor},rotate={:.5}] at {}",
                    -angle.to_degrees(),
                    point(p)
                )
            }
            Position::Relative(k, [dx, dy], [gx, gy]) => {
                if matches!(nodes[k].pos, Position::Along(..) | Position::OnEdge(..)) {
                    return Err("relative node depends on an edge label".into());
                }
                let x = if dx > 0. { "right" } else { "left" };
                let y = if dy > 0. { "below" } else { "above" };
                if dx == 0. {
                    format!("[{y}={gy:.4}bp of yn{k}]")
                } else if dy == 0. {
                    format!("[{x}={gx:.4}bp of yn{k}]")
                } else {
                    format!("[{y} {x}={gy:.4}bp and {gx:.4}bp of yn{k}]")
                }
            }
            Position::Matrix(..) | Position::Along(..) | Position::OnEdge(..) => continue,
        };
        writeln!(
            out,
            "\\node[{}] (yn{i}) {position} {{{}}};",
            style(node),
            text[i]
        )
        .unwrap();
    }
    for (i, path) in paths.iter().enumerate() {
        edge(&mut out, i, path, &nodes, &text, em)?;
    }
    out.push_str("\\end{tikzpicture}");
    Ok(out)
}

fn point([x, y]: Point) -> String {
    format!("({x:.4},{y:.4})")
}

// A sketch stores signed millipoints. Choose the shortest centimetre
// literal that would round to the same coordinate on import.
fn cm_point([x, y]: Point, mag: f32) -> String {
    let cm = |value: f32| {
        // Compare in the original physical units. Rounding 124157 mp
        // again after dividing by 1.095 would turn 4 cm into 3.99997.
        let mp = (f64::from(value) * f64::from(mag) * 1000.).round();
        let unit = 72_000. / 2.54 * f64::from(mag);
        let mut scale = 1.;
        for digits in 0..=6 {
            let candidate = (mp / unit * scale).round() / scale;
            if (candidate * unit).round() == mp {
                return if candidate == 0. {
                    "0".into()
                } else {
                    format!("{candidate:.digits$}")
                };
            }
            scale *= 10.;
        }
        format!("{:.7}", mp / unit)
    };
    format!("({},{})", cm(x), cm(-y))
}

fn color([r, g, b]: [u8; 3]) -> String {
    match [r, g, b] {
        [0, 0, 0] => "black".into(),
        [255, 255, 255] => "white".into(),
        [255, 0, 0] => "red".into(),
        [0, 255, 0] => "green".into(),
        [0, 0, 255] => "blue".into(),
        _ => format!("{{rgb,255:red,{r};green,{g};blue,{b}}}"),
    }
}

fn pen(style: Pen) -> String {
    let mut text = if style.width > 0. {
        format!("draw={},line width={:.4}bp", color(style.ink), style.width)
    } else {
        "draw=none".into()
    };
    if style.radius > 0. {
        write!(text, ",rounded corners={:.4}bp", style.radius).unwrap();
    }
    if let Some(fill) = style.fill {
        write!(text, ",fill={}", color(fill)).unwrap();
    }
    text
}

fn style(node: &Node) -> String {
    let mut style = if node.circle {
        format!(
            "circle,{}",
            pen(Pen {
                radius: 0.,
                ..node.pen
            })
        )
    } else {
        pen(node.pen)
    };
    if node.dashed {
        style.push_str(",dashed");
    }
    if let Some(w) = node.wrap {
        write!(style, ",text width={w:.4}bp").unwrap();
    }
    write!(
        style,
        ",align=center,minimum width={:.4}bp,minimum height={:.4}bp",
        node.min[0].max(0.),
        node.min[1].max(0.)
    )
    .unwrap();
    if matches!(node.pos, Position::Baseline(_)) {
        // Picture text uses its own reference point, without node padding.
        style.push_str(",outer sep=0pt");
    }
    if let Some(pad) = node.pad {
        write!(style, ",inner sep={pad:.4}bp").unwrap();
    }
    if let Position::Matrix(_, _, _, gap) = node.pos {
        write!(style, ",inner ysep={gap:.4}bp,anchor=base").unwrap();
    }
    style
}

fn command(p: Pen, extra: &str) -> String {
    if p.radius != 0. || (p.width > 0. && p.fill.is_some()) {
        return format!("\\path[{}{extra}]", pen(p));
    }
    let (cmd, ink) = if p.width > 0. {
        ("draw", p.ink)
    } else if let Some(fill) = p.fill {
        ("fill", fill)
    } else {
        ("path", [0; 3])
    };
    let mut options = String::new();
    if ink != [0; 3] {
        let name = color(ink);
        if name.starts_with('{') {
            options.push_str("color=");
        }
        options.push_str(&name);
    }
    if p.width > 0. && (p.width - 0.4 * 72. / 72.27).abs() > 0.0006 {
        write!(options, ",line width={:.4}bp", p.width).unwrap();
    }
    options.push_str(extra);
    if options.is_empty() {
        format!("\\{cmd}")
    } else {
        format!("\\{cmd}[{}]", options.trim_start_matches(','))
    }
}

fn shape(out: &mut String, path: &Path, point: impl Fn(Point) -> String + Copy) {
    let result = match *path {
        Path::Canvas(dim) => writeln!(
            out,
            r"\path[use as bounding box] (0,0) rectangle {};",
            point(dim)
        ),
        Path::Panel(a, b, p) => writeln!(
            out,
            "{} {} rectangle {};",
            command(p, ""),
            point(a),
            point(b)
        ),
        Path::DoubleArrow(a, b, bars, p) => {
            let tips = if bars { "|<->|" } else { "<->" };
            writeln!(
                out,
                r"\path[{},{tips}] {} -- {};",
                pen(p),
                point(a),
                point(b)
            )
        }
        Path::Segment(a, b, arrow, p) => {
            let head = if arrow { ",-Latex" } else { "" };
            writeln!(out, "{} {} -- {};", command(p, head), point(a), point(b))
        }
        Path::Oval(c, [x, y], p) => writeln!(
            out,
            "{} {} ellipse[x radius={x:.4}bp,y radius={y:.4}bp];",
            command(p, ""),
            point(c)
        ),
        Path::Plot(ref samples, split, smooth, closed, p) => {
            let points =
                |pts: &[Point]| pts.iter().copied().map(point).collect::<Vec<_>>().join(" ");
            let style = if smooth { "[smooth]" } else { "" };
            let plot = |pts: &[Point]| format!("plot{style} coordinates {{{}}}", points(pts));
            let (a, b) = samples.split_at(split);
            let first = if a.is_empty() {
                String::new()
            } else {
                format!("{} -- ", plot(a))
            };
            let end = if closed { " -- cycle" } else { "" };
            writeln!(out, "{} {first}{}{end};", command(p, ""), plot(b))
        }
        Path::Cubic(a, u, v, b, head, p) => {
            let mut opts = String::new();
            if head > 0. {
                write!(opts, ",-{{Latex[length={head:.4}bp]}}").unwrap();
            }
            writeln!(
                out,
                "{} {} .. controls {} and {} .. {};",
                command(p, &opts),
                point(a),
                point(u),
                point(v),
                point(b)
            )
        }
        Path::Circle(c, r, p) => writeln!(
            out,
            "{} {} circle[radius={r:.4}bp];",
            command(p, ""),
            point(c)
        ),
        Path::Quadratic(a, c, b, p) => {
            // PGF takes cubic controls. Degree elevation preserves the curve.
            let control = |[x, y]: Point| point([(x + 2. * c[0]) / 3., (y + 2. * c[1]) / 3.]);
            writeln!(
                out,
                "{} {} .. controls {} and {} .. {};",
                command(p, ""),
                point(a),
                control(a),
                control(b),
                point(b)
            )
        }
        Path::Trace(a, b, head, pattern, p) => {
            let mut options = String::new();
            if head > 0. {
                write!(options, ",-{{Latex[length={head:.4}bp]}}").unwrap();
            }
            options.push_str(match pattern {
                1 => ",dashed",
                2 => ",densely dashed",
                3 => ",loosely dashed",
                4 => ",densely dotted",
                _ => "",
            });
            writeln!(
                out,
                "{} {} -- {};",
                command(p, &options),
                point(a),
                point(b)
            )
        }
        Path::Brace(a, b, h, raise, p) => writeln!(
            out,
            r"\path[{},decorate,decoration={{brace,amplitude={h:.4}bp,raise={raise:.4}bp}}] {} -- {};",
            pen(p),
            point(a),
            point(b)
        ),
        Path::Arrow(..) | Path::Edge(..) | Path::Join(..) => return,
    };
    result.unwrap();
}

fn matrix(out: &mut String, nodes: &[Node], text: &[String]) -> Result<(), String> {
    let mut rows = 0;
    let mut cols = 0;
    let mut at = [[None; 24]; 24];
    let mut spacing = None;
    for (i, node) in nodes.iter().enumerate() {
        if let Position::Matrix(row, col, gap, _) = node.pos {
            rows = rows.max(row + 1);
            cols = cols.max(col + 1);
            if at[row][col].replace(i).is_some() || spacing.replace(gap).is_some_and(|s| s != gap) {
                return Err("inconsistent diagram matrix".into());
            }
        }
    }
    let Some([x, y]) = spacing else { return Ok(()) };
    // Explicit cell commands also work when a surrounding box already
    // tokenized all ampersands (including literal ones inside node text).
    writeln!(
        out,
        r"\matrix[inner sep=0pt,column sep={x:.4}bp,row sep={y:.4}bp] {{"
    )
    .unwrap();
    for row in &at[..rows] {
        for (col, i) in row[..cols].iter().enumerate() {
            if col > 0 {
                out.push_str(r"\pgfmatrixnextcell ");
            }
            if let Some(i) = *i {
                write!(
                    out,
                    r"\node[{}] (yn{i}) {{{}}}; ",
                    style(&nodes[i]),
                    text[i]
                )
                .unwrap();
            }
        }
        out.push_str("\\\\\n");
    }
    out.push_str("};\n");
    Ok(())
}

fn edge(
    out: &mut String,
    i: usize,
    path: &Path,
    nodes: &[Node],
    text: &[String],
    em: f32,
) -> Result<(), String> {
    if let Path::Join(n, [x, y], p, reverse, head, dash, stroke) = *path {
        let mut options = pen(stroke);
        if head > 0. {
            write!(options, ",-{{Latex[length={head:.4}bp]}}").unwrap();
        }
        options.push_str(match dash {
            1 => ",dashed",
            2 => ",densely dashed",
            3 => ",loosely dashed",
            4 => ",densely dotted",
            _ => "",
        });
        let compass = match (x as i8, y as i8) {
            (-1, -1) => "north west",
            (0, -1) => "north",
            (1, -1) => "north east",
            (-1, 0) => "west",
            (1, 0) => "east",
            (-1, 1) => "south west",
            (0, 1) => "south",
            (1, 1) => "south east",
            _ => "center",
        };
        let q = format!("(yn{n}.{compass})");
        let (a, b) = if reverse {
            (point(p), q)
        } else {
            (q, point(p))
        };
        writeln!(out, r"\path[{options}] {a} -- {b};").unwrap();
        return Ok(());
    }
    let (a, b, flags, bend, stroke, tip, shift, [mut dx, mut dy]) = match *path {
        Path::Edge(a, b, f, t, p, tip) => (a, b, f, t, p, tip, 0., [0., 0.]),
        Path::Arrow(a, b, f, t, shift, delta, p) => {
            (a, b, f, t, p, Tip::ComputerModern, shift, delta)
        }
        _ => return Ok(()),
    };
    if [a, b]
        .iter()
        .any(|&k| matches!(nodes[k].pos, Position::OnEdge(..) | Position::Along(..)))
    {
        return Err("connector endpoint is a label".into());
    }
    if shift != 0. {
        let (Position::Matrix(r1, c1, _, _), Position::Matrix(r2, c2, _, _)) =
            (nodes[a].pos, nodes[b].pos)
        else {
            return Err("shifted arrow requires matrix endpoints".into());
        };
        let x = c2 as f32 - c1 as f32;
        let y = r2 as f32 - r1 as f32;
        let len = x.hypot(y);
        if len == 0. {
            return Err("degenerate diagram arrow".into());
        }
        dx += shift * y / len;
        dy -= shift * x / len;
    }
    let mut options = if flags & 8 != 0 {
        "draw=none".into()
    } else {
        pen(stroke)
    };
    if flags & 16 != 0 {
        options.push_str(
            ",decorate,decoration={snake,amplitude=0.6mm,segment length=3mm,post length=2mm}",
        );
    }
    if flags & 4 != 0 {
        options.push_str(",dashed");
    }
    if flags & 8 == 0 {
        let head = match tip {
            // Match the filled lowercase PGF tip used by the native renderer.
            Tip::Stealth => "stealth",
            Tip::ComputerModern => "Computer Modern Rightarrow",
            Tip::Standard => "Latex",
        };
        let start = if flags & 2 != 0 { head } else { "" };
        let end = if flags & 1 != 0 { head } else { "" };
        if flags & 3 != 0 {
            write!(options, ",arrows={{{start}-{end}}}").unwrap();
        }
    }
    let bend = if bend != 0. {
        format!("[bend left={:.4}]", -bend.to_degrees())
    } else {
        String::new()
    };
    // An unqualified shifted node changes the direction used to find
    // its border. Straight matrix arrows share explicit border anchors
    // on the math axis, even when one cell contains deep scripts.
    let (start, finish) = match (nodes[a].pos, nodes[b].pos) {
        (Position::Matrix(r, c, ..), Position::Matrix(s, d, ..))
            if bend.is_empty() && r == s && c != d =>
        {
            dy -= 0.25 * em;
            if c < d {
                (".base east", ".base west")
            } else {
                (".base west", ".base east")
            }
        }
        (Position::Matrix(r, c, ..), Position::Matrix(s, d, ..))
            if bend.is_empty() && c == d && r != s =>
        {
            if r < s {
                (".south", ".north")
            } else {
                (".north", ".south")
            }
        }
        _ => ("", ""),
    };
    let end = |k| {
        let anchor = if k == a { start } else { finish };
        if dx != 0. || dy != 0. {
            format!("([xshift={dx:.5}bp,yshift={:.5}bp]yn{k}{anchor})", -dy)
        } else {
            format!("(yn{k}{anchor})")
        }
    };
    write!(out, r"\path[{options}] {} to{bend}", end(a)).unwrap();
    for (k, node) in nodes.iter().enumerate() {
        let side = match node.pos {
            Position::Along(n, s) if n == i => {
                if s > 0. {
                    "auto=left"
                } else if s < 0. {
                    "auto=right"
                } else {
                    "anchor=center"
                }
            }
            Position::OnEdge(n, [x, y]) if n == i => {
                if x < 0. {
                    "left"
                } else if x > 0. {
                    "right"
                } else if y < 0. {
                    "above"
                } else if y > 0. {
                    "below"
                } else {
                    "anchor=center"
                }
            }
            _ => continue,
        };
        write!(
            out,
            r" node[{},text={},midway,{side}] (yn{k}) {{{}}}",
            style(node),
            color(stroke.ink),
            text[k]
        )
        .unwrap();
    }
    writeln!(out, " {};", end(b)).unwrap();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::export;
    use super::{Path, Position, imported};

    #[test]
    fn centered_figures_keep_separate_tikz_paragraphs_and_default_units() {
        let sketch = concat!(
            "statement-end 1 layout\ngraph trace 0 0 113386 -85039 0 0 0 399 0 -1\n|\n",
            "statement-end 1 layout\nendgraph\n|\n",
        );
        let tex = export(&format!(
            "amsart 0 \n\n|11 letter 0 document left\nstatement-end 1 layout\ngroup figure centered htbp\n|\n{sketch}{sketch}statement-end 1 layout\nendgroup\n|\n"
        )).unwrap();
        let figure = tex.split_once(r"\begin{figure}").unwrap().1;
        assert_eq!(
            figure.matches(r"\draw (0,0) -- (4,3);").count(),
            2,
            "{figure}"
        );
        assert!(
            figure.contains("\\end{tikzpicture}\n\n  \\begin{tikzpicture}"),
            "{figure}"
        );
        assert!(!figure.contains(r"\makebox"));
        assert!(!tex.contains(r"\usetikzlibrary"));
    }

    #[test]
    fn class_magnification_affects_lengths_but_not_angles_or_indices() {
        let spec = "trace 0 0 136063 -102047 3600 2 0 478 255 -1";
        let labels = ["pin 24000 48000 1 -1 30000 0 0 600 0 0 0 -1 10 2400"];
        let (paths, nodes) = imported::diagram_at_magnification(spec, &labels, 1.2).unwrap();
        let Path::Trace(_, end, head, 2, pen) = paths[0] else {
            panic!()
        };
        assert_eq!(super::cm_point(end, 1.2), "(4,3)");
        assert_eq!(super::cm_point([124.157 / 1.095, 0.], 1.095), "(4,0)");
        assert!((pen.width - 0.3983).abs() < 0.0001 && (head - 3.).abs() < 0.001);
        assert_eq!(pen.ink, [0, 0, 255]);
        let Position::Pin(p, [1., -1.], angle) = nodes[0].pos else {
            panic!()
        };
        assert!((p[0] - 20.).abs() < 0.001 && (p[1] - 40.).abs() < 0.001);
        assert!((angle.to_degrees() - 30.).abs() < 0.001);
        assert_eq!(nodes[0].lines[0].0, 10);
        assert!((nodes[0].lines[0].1 - 2.).abs() < 0.001);
        assert!(imported::diagram_at_magnification(spec, &labels, 0.).is_err());
    }

    #[test]
    fn circle_pin_exports_the_tikz_shape_and_keeps_frame_options() {
        let input = concat!(
            "statement-end 1 layout\ngraph canvas 60000 40000|stealth 0 1 1 -12000 0 400 0 -1\n|\n",
            "statement-end 1 layout\nnode pin 20000 20000 0 0 0 0 0 0 2000 400 0 -1 frame 1 0 circle 10 0\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|A\n",
            "statement-end 1 layout\nnode pin 50000 35000 0 0 0 0 0 0 0 400 0 -1 circle 10 0\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|B\nstatement-end 1 layout\nendgraph\n|\n",
        );
        let tex = export(input).unwrap();
        assert!(tex.contains("arrows={-stealth}"), "{tex}");
        let node = tex.lines().find(|s| s.contains(r"\node[")).unwrap();
        assert!(
            node.contains("circle,") && node.contains(",dashed"),
            "{node}"
        );
        assert!(!node.contains("rounded corners"), "{node}");
        let rect = export(&input.replace(" circle", "")).unwrap();
        assert!(rect.contains("rounded corners=2.0000bp"), "{rect}");
    }

    #[test]
    fn matrix_arrows_use_explicit_math_axis_anchors() {
        let input = concat!(
            "statement-end 1 layout\ngraph arrow 0 1 1 0 4718 0 0 0 399 0 -1\n|\n",
            "statement-end 1 layout\nnode matrix 0 0 59776 39851 2145 0 0 2145 0 0 0 -1 10 0\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|A\n",
            "statement-end 1 layout\nnode matrix 0 1 59776 39851 2145 0 0 2145 0 0 0 -1 10 0\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|B\nstatement-end 1 layout\nendgraph\n|\n",
        );
        let horizontal = export(input).unwrap();
        assert!(horizontal.contains("yn0.base east)") && horizontal.contains("yn1.base west)"));
        let vertical = export(&input.replace("matrix 0 1", "matrix 1 0")).unwrap();
        assert!(vertical.contains("yn0.south)") && vertical.contains("yn1.north)"));
        assert!(export(&input.replace("matrix 0 1", "matrix 0 0")).is_err());
        assert!(export(&input.replace("arrow 0 1", "arrow 0 2")).is_err());
    }

    #[test]
    fn diagrams_preserve_curves_and_escape_text_and_reject_invalid_geometry() {
        let input = concat!(
            "statement-end 1 layout\ngraph canvas 60000 40000|quadratic 0 0 30000 15000 60000 0 0 399 0 -1\n|\n",
            "statement-end 1 layout\nnode baseline 1000 30000 0 0 0 0 0 0 -1 10 0\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|x&y\nstatement-end 1 layout\nendgraph\n|\n",
        );
        let result = export(input).unwrap();
        assert!(result.contains(r"\begin{tikzpicture}"));
        assert!(
            result.contains(".. controls (20.00") && result.contains("and (40.00"),
            "{result}"
        );
        assert!(result.contains(r"x\&y"));
        for invalid in [
            input.replace("30000 15000", "30000 NaN"),
            input.replace("baseline", "west\\input"),
            input.replace("baseline 1000 30000", "labelabove 1 0"),
            input.replace("endgraph", "endtable"),
            input.replace("canvas 60000 40000", "line 0 2 1 0 0 399 0 -1"),
        ] {
            assert!(export(&invalid).is_err());
        }
    }
}
