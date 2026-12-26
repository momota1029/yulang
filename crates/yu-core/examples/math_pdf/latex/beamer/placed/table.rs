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

fn paragraph(
    paper: &mut Paper,
    head: &Span,
    parts: &[Span],
    base: &Style,
    em: f32,
) -> Result<String, String> {
    if head.kind == "drawing" {
        let w = head.lines[0].width.max(0.01);
        let image = panels::render_with_unit("drawing", &head.text, Some(10))?;
        return Ok(format!(r"\resizebox{{{w:.3}bp}}{{!}}{{{image}}}"));
    }
    if head.kind == "display" {
        let formula = math::formula(&head.text)?;
        return Ok(format!(r"$\displaystyle {formula}$"));
    }
    let style = Style::read(head).ok_or("missing table font")?;
    let mut text = String::new();
    for part in parts {
        if part.kind == "inline-rule" {
            text.push_str(&inline(part, &mut paper.index)?.ok_or("missing table style")?);
            continue;
        }
        let mut tex = inline_body(part, &mut paper.index)?.ok_or("missing table text")?;
        if part.kind == "page" {
            let key = super::super::super::key(part.name);
            tex = format!(r"\hyperref[{key}]{{\pageref*{{{key}}}}}");
        }
        let t = tex.trim_matches(['\n', '\r']);
        if part.kind == "glue"
            || (style.face == base.face
                && style.bold == base.bold
                && (style.text_size(part) - em).abs() < 0.01)
        {
            if let Some((_, [r, g, b])) = part.slide_style
                && [r, g, b] != [0; 3]
                && !t.trim().is_empty()
            {
                write!(text, r"{{\color[RGB]{{{r},{g},{b}}}{t}}}").unwrap();
            } else {
                text.push_str(t);
            }
        } else {
            styled(&mut text, &style, part, t);
        }
    }
    Ok(text)
}

fn render(table: &SlideTable, base: &Style, text: &[String]) -> Result<String, String> {
    let spec = table.spec;
    let (columns, padding) = column_spec(spec, &table.columns, 1.)?;
    let font = base.face;
    let bold = if base.bold { r"\bfseries" } else { "" };
    let mut out = format!(
        r"\begin{{textblock*}}{{{:.4}bp}}({:.4}bp,{:.4}bp)
{font}\fontsize{{{:.5}bp}}{{{:.5}bp}}\selectfont{bold}
\setlength{{\tabcolsep}}{{{padding:.5}bp}}
",
        table.width, table.x, table.y, table.em, table.leading
    );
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
                write!(out, r"\multicolumn{{{}}}{{{align}}}{{", c.span).unwrap();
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
    let Some(base) = Style::read(head) else {
        return Ok(None);
    };
    // Check the entire span run before changing the reference index. Leave
    // non-table decorations and partially placed frames to the line exporter.
    let mut chunks = Vec::new();
    let mut rest = body;
    for _ in &table.cells {
        let Some((h, tail)) = rest.split_first() else {
            return Ok(None);
        };
        if h.lines.is_empty()
            || (h.kind == "display" && super::group_display(h, h.lines))
            || h.lines.iter().any(|l| l.layer.is_some())
            || !h.slide_tag().is_some_and(|t| t.contains(" cell "))
            || Style::read(h).is_none()
        {
            return Ok(None);
        }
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
        chunks.push((h, &tail[..n]));
        rest = &tail[n..];
    }
    let em = table.em * (72.27 / 72.);
    let text = chunks
        .into_iter()
        .map(|(h, parts)| paragraph(paper, h, parts, &base, em))
        .collect::<Result<Vec<_>, _>>()?;
    out.push_str(&render(table, &base, &text)?);
    Ok(Some(body.len() - rest.len()))
}
