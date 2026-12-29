//! A measured table is one movable object. Let TeX wrap the original
//! paragraphs in its columns instead of fixing every line to the slide.
use super::super::super::{
    imported_table::{column_spec, rule},
    inline, math, panels,
};
use super::{Paper, Span, Style, inline_body, styled};
use std::fmt::Write;
use yu_core::typeset::pdf::mixed::{Alignment, SlideTable};

fn side(align: Option<Alignment>) -> char {
    match align {
        Some(Alignment::Left) => 'l',
        Some(Alignment::Right) => 'r',
        _ => 'c',
    }
}

struct TableStyle<'a> {
    font: &'a Style,
    points: f32,
    color: [u8; 3],
}

fn ink(part: &Span) -> [u8; 3] {
    part.slide_style.map_or([0; 3], |(_, ink)| ink)
}

fn paragraph(
    paper: &mut Paper,
    head: &Span,
    parts: &[Span],
    style: &Style,
    base: &TableStyle,
) -> Result<String, String> {
    if head.kind == "drawing" {
        let w = head.lines[0].width.max(0.01);
        let image = panels::render_with_unit("drawing", &head.text, Some(10))?;
        let box_tex = format!(r"\resizebox{{{w:.3}bp}}{{!}}{{{image}}}");
        // A padded QR code has ink below its baseline. A naked
        // resizebox would turn that depth into height and then add
        // the array strut and the optional row gap for a second time.
        let depth = head.lines[0].depth;
        return Ok(if depth > 0. {
            format!(r"\raisebox{{-{depth:.3}bp}}{{{box_tex}}}")
        } else {
            box_tex
        });
    }
    if head.kind == "display" {
        let formula = math::formula(&head.text)?;
        return Ok(format!(r"$\displaystyle {formula}$"));
    }
    let mut text = String::new();
    // Keep a run of ordinary text and inline math in one font group.
    // Repeating \selectfont between them can swallow a leading space.
    let mut parts = parts.iter().peekable();
    while let Some(part) = parts.next() {
        if part.kind == "inline-rule" {
            text.push_str(&inline(part, &mut paper.index)?.ok_or("missing table style")?);
            continue;
        }
        let mut tex = inline_body(part, &mut paper.index)?.ok_or("missing table text")?;
        if part.kind == "page" && part.family != "page-number" {
            let key = paper.index.label_key(part.name);
            tex = format!(r"\hyperref[{key}]{{\pageref*{{{key}}}}}");
        }
        if matches!(part.kind, "text" | "inline") {
            while let Some(next) = parts.next_if(|p| {
                matches!(p.kind, "text" | "inline")
                    && ink(p) == ink(part)
                    && style.text_size(p) == style.text_size(part)
            }) {
                let value = inline_body(next, &mut paper.index)?.ok_or("missing table text")?;
                tex.push_str(value.trim_matches(['\n', '\r']));
            }
        }
        let t = tex.trim_matches(['\n', '\r']);
        if part.kind == "glue"
            || (style.face == base.font.face
                && style.bold == base.font.bold
                && (style.text_size(part) - base.points).abs() < 0.01)
        {
            let [r, g, b] = ink(part);
            if [r, g, b] != base.color && !t.trim().is_empty() {
                write!(text, r"\textcolor[RGB]{{{r},{g},{b}}}{{{t}}}").unwrap();
            } else {
                text.push_str(t);
            }
        } else {
            // A color special in vertical mode creates a separate first
            // line in a p or X column, lowering the next row by a strut.
            if text.is_empty() {
                text.push_str(r"\leavevmode");
            }
            styled(&mut text, style, part, t);
        }
    }
    Ok(text)
}

fn render(table: &SlideTable, base: &TableStyle, text: &[String]) -> Result<String, String> {
    let spec = table.spec;
    let (columns, padding) = column_spec(spec, &table.columns, 1.)?;
    let font = base.font.face;
    let bold = if base.font.bold { r"\bfseries" } else { "" };
    let mut out = format!(
        r"\begin{{textblock*}}{{{:.4}bp}}({:.4}bp,{:.4}bp)
{font}\fontsize{{{:.3}pt}}{{{:.5}bp}}\selectfont{bold}
",
        table.width, table.x, table.y, base.points, table.leading
    );
    let [r, g, b] = base.color;
    if [r, g, b] != [0; 3] {
        writeln!(out, r"\color[RGB]{{{r},{g},{b}}}").unwrap();
    }
    writeln!(out, r"\setlength{{\tabcolsep}}{{{padding:.5}bp}}").unwrap();
    if (spec.stretch - 1.).abs() > 0.0001 {
        writeln!(
            out,
            r"\renewcommand{{\arraystretch}}{{{:.4}}}",
            spec.stretch
        )
        .unwrap();
    }
    if (spec.stroke - 0.4 * 72. / 72.27).abs() > 0.001 {
        writeln!(
            out,
            r"\setlength{{\arrayrulewidth}}{{{:.4}bp}}",
            spec.stroke
        )
        .unwrap();
    }
    let flex = table.columns.iter().any(|c| c.flexible);
    let env = if flex { "tabularx" } else { "tabular" };
    let width = if flex { r"{\linewidth}" } else { "" };
    out.push_str("\\noindent\n");
    writeln!(out, r"\begin{{{env}}}{width}{{{columns}}}").unwrap();
    let mut at = 0;
    for row in table.cells.chunk_by(|a, b| a.row == b.row) {
        let start = row[0];
        let before = rule(start.before);
        if !before.is_empty() {
            writeln!(out, "{before}").unwrap();
        }
        for cell in row.chunk_by(|a, b| a.column == b.column) {
            let c = cell[0];
            if c.column != 0 {
                out.push_str(" & ");
            }
            let contents = &text[at..at + cell.len()];
            at += cell.len();
            let align = side(c.side);
            if c.span > 1 {
                // \multicolumn replaces the full preamble, including
                // any removed outer padding on this part of the row.
                let left = if c.column == 0 && spec.left == 0. {
                    "@{}"
                } else {
                    ""
                };
                let right = if c.column + c.span == table.columns.len() && spec.right == 0. {
                    "@{}"
                } else {
                    ""
                };
                write!(out, r"\multicolumn{{{}}}{{{left}{align}{right}}}{{", c.span).unwrap();
            }
            let col = table.columns[c.column];
            if c.stack || (contents.len() > 1 && col.width.is_none() && !col.flexible) {
                write!(out, r"\shortstack[{align}]{{{}}}", contents.join(r" \\ ")).unwrap();
            } else {
                out.push_str(&contents.join(r"\par "));
            }
            if c.span > 1 {
                out.push('}');
            }
        }
        out.push_str(r" \\");
        if start.gap != 0. {
            write!(out, r"[{:.4}bp]", start.gap).unwrap();
        }
        out.push('\n');
        let after = rule(start.after);
        if !after.is_empty() {
            writeln!(out, "{after}").unwrap();
        }
        if start.space_after != 0. {
            writeln!(out, r"\addlinespace[{:.4}bp]", start.space_after).unwrap();
        }
    }
    writeln!(out, "\\end{{{env}}}\n\\end{{textblock*}}").unwrap();
    Ok(out)
}

pub(in super::super) fn write_table(
    paper: &mut Paper,
    body: &[Span],
    out: &mut String,
) -> Result<Option<usize>, String> {
    let Some(head) = body.first() else {
        return Ok(None);
    };
    let Some(table) = head.lines.first().and_then(|line| line.table.as_deref()) else {
        return Ok(None);
    };
    if table.cells.is_empty()
        || table
            .cells
            .iter()
            .any(|c| c.span == 0 || c.column.saturating_add(c.span) > table.columns.len())
    {
        return Ok(None);
    }
    // Check the entire span run before changing the reference index. Leave
    // non-table decorations and partially placed frames to the line exporter.
    let mut chunks = Vec::with_capacity(table.cells.len());
    let mut rest = body;
    for _ in &table.cells {
        let Some((h, tail)) = rest.split_first() else {
            return Ok(None);
        };
        if h.lines.is_empty()
            || (h.kind == "display" && super::group_display(h, h.lines))
            || !h.slide_tag().is_some_and(|t| t.contains(" cell "))
        {
            return Ok(None);
        }
        let Some(style) = Style::read(h) else {
            return Ok(None);
        };
        let n = tail
            .iter()
            .take_while(|p| {
                matches!(
                    p.kind,
                    "text"
                        | "glue"
                        | "inline"
                        | "inline-rule"
                        | "ref"
                        | "auto-ref"
                        | "prefix-ref"
                        | "page"
                        | "citation"
                        | "caption"
                )
            })
            .count();
        if h.kind != "paragraph" && n != 0 {
            return Ok(None);
        }
        chunks.push((h, &tail[..n], style));
        rest = &tail[n..];
    }
    // A table with one text style needs only one font and color switch.
    // A drawing or separate display retains the surrounding table defaults.
    let mut base = TableStyle {
        font: &chunks[0].2,
        points: table.em * (72.27 / 72.),
        color: [0; 3],
    };
    if chunks.iter().all(|(h, _, _)| h.kind == "paragraph") {
        let mut styles = chunks.iter().flat_map(|(_, parts, style)| {
            parts
                .iter()
                .filter(|part| !matches!(part.kind, "inline-rule" | "glue"))
                .map(move |part| (style.text_size(part), ink(part)))
        });
        if let Some((points, color)) = styles.next() {
            let (same_size, same_color) = styles.fold((true, true), |(s, c), (p, i)| {
                (s && p == points, c && i == color)
            });
            if same_size {
                base.points = points;
            }
            if same_color {
                base.color = color;
            }
        }
    }
    let text = chunks
        .iter()
        .map(|(h, parts, style)| paragraph(paper, h, parts, style, &base))
        .collect::<Result<Vec<_>, _>>()?;
    let tex = render(table, &base, &text)?;
    for ((h, _, _), cell) in chunks.iter().zip(&table.cells) {
        for (index, line) in h.lines.iter().enumerate() {
            super::backdrop(out, line, if index == 0 { cell.grid_strokes } else { 0 });
        }
    }
    out.push_str(&tex);
    Ok(Some(body.len() - rest.len()))
}
