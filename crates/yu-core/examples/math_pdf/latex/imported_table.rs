//! Read the evaluated table structure. Only table dimensions, alignments
//! and rules accepted by the PDF reader can enter the LaTeX preamble.
use super::{Index, Span, Tex, take_text};
use std::fmt::Write;
use yu_core::typeset::pdf::mixed::{
    Alignment,
    japanese::imported::{self, CellLayout, Rule},
};

pub(super) fn rule(value: Rule) -> &'static str {
    match value {
        Rule::Top => r"\toprule",
        Rule::Middle => r"\midrule",
        Rule::Bottom => r"\bottomrule",
        Rule::Line => r"\hline",
        Rule::None => "",
    }
}

pub(super) fn signal<'a>(s: &Span<'a>) -> Option<&'a str> {
    (s.kind == "statement-end" && s.family == "layout").then_some(s.name)
}

pub(super) fn long(settings: &str) -> bool {
    imported::table(settings).is_ok_and(|(spec, _)| spec.long.is_some())
}

pub(super) fn before_longtable(body: &mut String, index: &Index) {
    // LTpre follows the actual depth of the last printed line. A
    // zero-width strut restores the JFM minimum without shrinking math.
    if body.ends_with(|c| super::japanese_letter(c) || "。、，．」』）".contains(c))
        && let Some(depth) = index.metrics.and_then(|m| m.js_depth())
    {
        write!(
            body,
            r"\ifhmode\vrule height0pt depth{depth:.6}em width0pt\relax\fi"
        )
        .unwrap();
    }
}

// Keep one editable command per column layout. Repeating box widths in
// every row makes corrections to a lecture's index unnecessarily noisy.
#[derive(Default)]
pub(super) struct IndexRows(std::collections::BTreeMap<[u16; 3], String>);

impl IndexRows {
    pub(super) fn write(
        &mut self,
        settings: &str,
        spans: &mut &[Span],
        index: &mut Index,
        out: &mut String,
    ) -> Result<(), String> {
        let tabs = imported::index_columns(settings)?;
        let mut suffix = self.0.len();
        let command = self.0.entry(tabs).or_insert_with(|| {
            let mut name = String::from("indexrow");
            while suffix > 0 {
                suffix -= 1;
                name.push(char::from(b'A' + (suffix % 26) as u8));
                suffix /= 26;
            }
            name
        });
        super::start_line(out);
        write!(out, r"\{command}").unwrap();
        for n in 0..4 {
            if n > 0 {
                let (_, rest) = spans
                    .split_first()
                    .filter(|(s, _)| signal(s) == Some("index-cell"))
                    .ok_or("missing index row field")?;
                *spans = rest;
            }
            write!(out, "{{{}}}", take_text(spans, index)?).unwrap();
        }
        out.push('\n');
        Ok(())
    }

    pub(super) fn declare(&self, out: &mut String) {
        for (&tabs, command) in &self.0 {
            let [page, symbol, tail] = tabs.map(|n| f64::from(n) / 1000.);
            writeln!(out, r"\newcommand{{\{command}}}[4]{{\par\noindent%").unwrap();
            if page > 0. {
                writeln!(out, r"  \makebox[{page}\linewidth][l]{{#1}}%").unwrap();
                writeln!(out, r"  \makebox[{symbol}\linewidth][l]{{#2}}%").unwrap();
                out.push_str("  #3\\hfill #4\\par}\n");
            } else {
                writeln!(out, r"  \makebox[{symbol}\linewidth][l]{{#1}}%").unwrap();
                out.push_str(r"  #2\hfill #3\quad ");
                if tail > 0. {
                    write!(out, r"\makebox[{tail}em][r]{{#4}}").unwrap();
                } else {
                    out.push_str("#4");
                }
                out.push_str("\\par}\n");
            }
        }
    }
}

/// Consume the three editable paragraphs as one formula index entry.
/// The generated TeX remeasures the expression at the current line width.
pub(super) fn formula(settings: &str, spans: &mut &[Span], index: &mut Index) -> Tex {
    let imported::FormulaIndex {
        label,
        column,
        limit,
    } = imported::FormulaIndex::read(settings)?;
    let title = take_text(spans, index)?;
    let mut field = |name: &str| -> Tex {
        let (_, tail) = spans
            .split_first()
            .filter(|(s, _)| s.kind == "paragraph" && s.family == "layout" && s.name == name)
            .ok_or("missing formula entry field")?;
        *spans = tail;
        take_text(spans, index)
    };
    let math = field("entry-math")?;
    let locator = field("entry-locator")?;
    let short = if label == 0. {
        format!(r"\makebox[{column:.6}\linewidth][l]{{{title}}}")
    } else {
        format!(
            r"\parbox[c]{{{label:.6}\linewidth}}{{\raggedright {title}}}\hspace{{{:.6}\linewidth}}",
            column - label
        )
    };
    Ok(format!(
        r"
\par\noindent\begin{{minipage}}{{\linewidth}}%
\setbox0=\hbox{{{math}}}%
\ifdim\wd0>{limit:.6}\linewidth
{title}\hfill {locator}\par\nobreak\noindent\hspace{{1em}}\box0%
\else
{short}\box0\hfill {locator}%
\fi\end{{minipage}}\par
"
    ))
}

pub(super) fn column_spec(
    spec: imported::Spec,
    columns: &[imported::Col],
    mag: f32,
) -> Result<(String, f32), String> {
    columns_for(spec, columns, mag, None, false, |n| {
        super::beamer::size_command(u16::from(n), 10)
    })
}

fn boundary(
    preamble: &mut String,
    spec: imported::Spec,
    count: usize,
    i: usize,
    mag: f32,
    plain_tabular: bool,
) {
    let plain = spec.bars == 0 || spec.advance || plain_tabular;
    let padding = if plain { spec.gap / 2. } else { 0. };
    let space = |n: f32| format!("@{{\\hspace{{{:.5}bp}}}}", n / mag);
    let (l, r) = if i == 0 {
        (0., spec.left)
    } else if i == count {
        (spec.right, 0.)
    } else {
        (spec.gap / 2., spec.gap / 2.)
    };
    // The array package reserves stroke width; ordinary tabular
    // overlaps the gutter instead. Divide the correction equally.
    let bar = spec.bars & (1 << i) != 0;
    if plain {
        let edge = i == 0 || i == count;
        let custom = edge && (l + r - padding).abs() > 0.0001;
        let outer = if !custom {
            String::new()
        } else if l + r == 0. {
            String::from("@{}")
        } else {
            space(l + r)
        };
        if i != 0 {
            preamble.push_str(&outer);
        }
        if bar {
            preamble.push('|');
        }
        if i == 0 {
            preamble.push_str(&outer);
        }
    } else if bar {
        let inset = if spec.advance { 0. } else { spec.stroke * 0.5 };
        write!(preamble, "{}|{}", space(l - inset), space(r - inset)).unwrap();
    } else {
        preamble.push_str(&space(l + r));
    }
}

fn columns_for(
    spec: imported::Spec,
    columns: &[imported::Col],
    mag: f32,
    ratios: Option<&str>,
    plain_tabular: bool,
    size_command: impl Fn(u8) -> String,
) -> Result<(String, f32), String> {
    // The common LaTeX case needs only tabcolsep and perhaps @{} at
    // the edges. Keep explicit glue for overlapping vertical strokes.
    let plain = spec.bars == 0 || spec.advance || plain_tabular;
    let padding = if plain { spec.gap / 2. } else { 0. };
    let mut preamble = String::new();
    for i in 0..=columns.len() {
        if spec.spread != 0 && i == 1 {
            preamble.push_str(r"@{\extracolsep{\fill}}");
            if spec.bars & (1 << i) != 0 {
                preamble.push('|');
            }
        } else {
            boundary(&mut preamble, spec, columns.len(), i, mag, plain_tabular);
        }
        if let Some(col) = columns.get(i) {
            let paragraph = col.width.is_some() || col.flexible;
            let align = if paragraph {
                match col.align {
                    Alignment::Left => r"\raggedright\arraybackslash",
                    Alignment::Center => r"\centering\arraybackslash",
                    Alignment::Right => r"\raggedleft\arraybackslash",
                    Alignment::Justify => "",
                }
            } else {
                ""
            };
            if !align.is_empty() || col.color.is_some() || col.size.is_some() {
                preamble.push_str(">{");
                preamble.push_str(align);
                if let Some([r, g, b]) = col.color {
                    // A colour whatsit before the first line would give
                    // a p column a zero-height top box.
                    if paragraph {
                        preamble.push_str(r"\leavevmode");
                    }
                    write!(preamble, r"\color[RGB]{{{r},{g},{b}}}").unwrap();
                }
                if let Some(n) = col.size {
                    preamble.push_str(&size_command(n));
                }
                preamble.push('}');
            }
            if paragraph {
                if let Some(width) = col.width {
                    // The spec has been validated by the table reader. Use
                    // numeric values only; never splice column text into TeX.
                    let relative = ratios
                        .and_then(|list| list.split(',').nth(i))
                        .and_then(|raw| raw.trim_matches('|').rsplit(':').next()?.strip_suffix('%'))
                        .and_then(|n| n.parse::<f64>().ok())
                        .filter(|n| n.is_finite() && *n > 0.);
                    if let Some(n) = relative {
                        write!(preamble, "p{{{}\\linewidth}}", n / 100.).unwrap();
                    } else {
                        write!(preamble, "p{{{:.4}bp}}", width / mag).unwrap();
                    }
                } else {
                    preamble.push('X');
                }
            } else {
                preamble.push(match col.align {
                    Alignment::Left => 'l',
                    Alignment::Center => 'c',
                    Alignment::Right => 'r',
                    Alignment::Justify => return Err("missing column width".into()),
                });
            }
        }
    }
    Ok((preamble, padding / mag))
}

pub(super) enum Placement<'a> {
    Body,
    CenteredFloat,
    AfterRunIn,
    Centered,
    Slide {
        base: u16,
        current: u16,
        plain: bool,
        centered: bool,
    },
    LongCaption(&'a str, &'a str, &'a str),
}

// A coloured paragraph starts with a declaration in the alignment
// group. Keep nested colours, but omit redundant wrappers on each run.
fn painted_cell(spans: &mut &[Span], index: &mut Index, ink: [u8; 3]) -> Tex {
    let n = spans
        .iter()
        .position(|s| signal(s).is_some() || s.kind == "paragraph")
        .unwrap_or(spans.len());
    let mut local = spans[..n].to_vec();
    for span in &mut local {
        if span.article_ink == Some(ink) {
            span.article_ink = None;
        }
    }
    let mut rest = local.as_slice();
    let text = take_text(&mut rest, index)?;
    *spans = &spans[n - rest.len()..];
    Ok(text)
}

pub(super) fn render(
    settings: &str,
    spans: &mut &[Span],
    index: &mut Index,
    (em, leading): (f32, f32),
    ams: Option<u8>,
    placement: Placement<'_>,
) -> Tex {
    let (spec, mut columns) = imported::table(settings)?;
    while let Some((first, rest)) = spans.split_first()
        && let Some(text) = signal(first).and_then(|s| s.strip_prefix("column-style "))
    {
        imported::Col::set_style(&mut columns, text)?;
        *spans = rest;
    }
    // Measured columns, stroke and padding are physical PDF lengths.
    // jsclasses applies TeX's magnification to every unqualified bp.
    // Fonts already come from the pre-magnification em passed above.
    let mag = index.metrics.and_then(|m| m.native_mag).unwrap_or(1.);
    let flexible = columns.iter().any(|c| c.flexible);
    if flexible && spec.long.is_some() {
        return Err("X columns need a single tabularx".into());
    }
    let slide = matches!(placement, Placement::Slide { .. });
    // Inside a document the column fractions follow the current line
    // width. Keep stand-alone fragments in their measured physical units.
    let ratios = if (slide || index.metrics.is_some() || ams.is_some()) && spec.scale == 1. {
        settings.split_whitespace().find(|s| s.contains('%'))
    } else {
        None
    };
    let plain_tabular = matches!(placement, Placement::Slide { plain: true, .. });
    // \paragraph delays its title until the next horizontal material.
    // A full-width box would put both on the same line. A center
    // environment gives a centered table its own paragraph and group.
    let center = match placement {
        Placement::Slide { centered, .. } => centered || spec.centered,
        Placement::AfterRunIn | Placement::Centered => spec.centered && spec.long.is_none(),
        _ => false,
    };
    // A centered float is already a local paragraph with its own
    // alignment. Only add a group if we change lengths or font size.
    let native = slide || ams.is_some() || index.metrics.is_some_and(|m| m.native_mag.is_some());
    let size_command = |n| {
        if native
            && spec.scale == 1.
            && let Some(name) = super::article::size_command(n)
        {
            return format!(r"\{name}");
        }
        let (size, pitch) = if let Some(base) = ams {
            imported::ams_table_dimensions(base, n)
        } else {
            imported::dimensions(n, em, leading)
        };
        format!(
            r"\linespread{{1}}\fontsize{{{:.5}bp}}{{{:.5}bp}}\selectfont",
            size * spec.scale,
            pitch * spec.scale,
        )
    };
    let (preamble, padding) =
        columns_for(spec, &columns, mag, ratios, plain_tabular, size_command)?;
    let pt = 72. / 72.27;
    let default_padding = if ams.is_some() { 5. } else { 6. };
    let set_padding = !native || (padding - default_padding * pt).abs() > 0.001;
    let set_stroke = !native || (spec.stroke / mag - 0.4 * pt).abs() > 0.001;
    let in_float = matches!(placement, Placement::CenteredFloat) && spec.long.is_none();
    let plain = in_float
        && !set_padding
        && !set_stroke
        && spec.size == 10
        && spec.scale == 1.
        && spec.stretch == 1.;
    let mut out = String::from(if plain {
        ""
    } else if center {
        "\n\\begin{center}\n"
    } else if matches!(placement, Placement::AfterRunIn) {
        "\\leavevmode\\par\n\\begingroup\n"
    } else {
        "\n\\par\\begingroup\n"
    });
    let boxed = !center && !in_float && spec.centered && spec.width != 100 && spec.spread != 100;
    if let Placement::Slide { base, current, .. } = placement
        && spec.scale == 1.
    {
        if u16::from(spec.size) != current {
            writeln!(
                out,
                "{}",
                super::beamer::size_command(u16::from(spec.size), base)
            )
            .unwrap();
        }
    } else if !plain {
        // An explicit size without a LaTeX size command, and a scaled
        // tabular, still use the AMS strut rather than the grid leading.
        writeln!(out, "{}", size_command(spec.size)).unwrap();
    }
    // Let the class supply ordinary tabcolsep and rule defaults. Lengths
    // in the measured table are rounded to one thousandth of a PDF point.
    if set_padding {
        writeln!(out, r"\setlength{{\tabcolsep}}{{{padding:.5}bp}}").unwrap();
    }
    if slide && spec.stretch != 1. {
        writeln!(out, r"\renewcommand{{\arraystretch}}{{{}}}", spec.stretch).unwrap();
    } else if !native || spec.stretch != 1. {
        writeln!(
            out,
            r"\renewcommand{{\arraystretch}}{{{:.4}}}",
            spec.stretch
        )
        .unwrap();
    }
    if set_stroke {
        writeln!(
            out,
            r"\setlength{{\arrayrulewidth}}{{{:.4}bp}}",
            spec.stroke / mag
        )
        .unwrap();
    }
    if let Some(align) = spec.long {
        // Native Japanese classes and ordinary article use the class's
        // \bigskipamount (12pt plus 4pt minus 4pt for article). It does
        // not scale with the body font in 11pt and 12pt articles.
        if index.metrics.is_none_or(|m| m.jsclasses()) {
            let skip = 1.2 * em;
            writeln!(
                out,
                r"\setlength{{\LTpre}}{{{skip:.5}bp}}\setlength{{\LTpost}}{{\LTpre}}"
            )
            .unwrap();
        }
        if let Placement::LongCaption(name, _, _) = placement {
            writeln!(out, r"\renewcommand{{\tablename}}{{{name}}}").unwrap();
            if name.ends_with(super::japanese_letter)
                && let Some(depth) = index.metrics.and_then(|m| m.js_depth())
            {
                // jsclasses separates 表 and its number with xkanjiskip.
                writeln!(
                    out,
                    r"\makeatletter
\renewcommand{{\fnum@table}}{{\vrule height0pt depth{depth:.6}em width0pt\relax\tablename\nobreak\CJKecglue\thetable}}
\makeatother"
                ).unwrap();
            }
        }
        writeln!(out, r"\begin{{longtable}}[{align}]{{{preamble}}}").unwrap();
        if let Placement::LongCaption(_, text, label) = placement {
            writeln!(out, r"\caption{{{text}}}{label}\\").unwrap();
        }
    } else {
        if matches!(placement, Placement::LongCaption(..)) {
            return Err("longtable caption before ordinary tabular".into());
        }
        if !center && !in_float {
            out.push_str(r"\noindent");
        }
        if flexible {
            writeln!(out, "\\begin{{tabularx}}{{\\linewidth}}{{{preamble}}}").unwrap();
        } else {
            if boxed {
                out.push_str("\\makebox[\\linewidth][c]{%\n");
            }
            let fraction = match spec.width.max(spec.spread) {
                0 | 100 => String::new(),
                n => format!("0.{n:02}"),
            };
            if spec.width != 0 {
                writeln!(out, r"\resizebox{{{fraction}\linewidth}}{{!}}{{%").unwrap();
            }
            if spec.spread != 0 {
                writeln!(
                    out,
                    r"\begin{{tabular*}}{{{fraction}\linewidth}}{{{preamble}}}"
                )
                .unwrap();
            } else {
                writeln!(out, "\\begin{{tabular}}{{{preamble}}}").unwrap();
            }
        }
    }
    let header_start = out.len();
    let mut rows = 0;
    loop {
        let (marker, rest) = spans.split_first().ok_or("missing end of table")?;
        let name = signal(marker).ok_or("missing row in table")?;
        *spans = rest;
        if name == "endtable" {
            if rows == 0 {
                return Err("empty table".into());
            }
            break;
        }
        let (before, after) = name
            .strip_prefix("row ")
            .and_then(|s| s.split_once(' '))
            .ok_or("invalid table row")?;
        let mut cells: Vec<Vec<String>> = vec![];
        let cell = |span: &Span| match signal(span)? {
            "cell" => Some(CellLayout::Column),
            "cell auto" if slide && span.level == 1 => Some(CellLayout::Column),
            "cell auto:stack" | "cell center:stack" if slide && span.level == 1 => {
                Some(CellLayout::Stack(Alignment::Center))
            }
            "cell left:stack" if slide && span.level == 1 => {
                Some(CellLayout::Stack(Alignment::Left))
            }
            "cell right:stack" if slide && span.level == 1 => {
                Some(CellLayout::Stack(Alignment::Right))
            }
            name => CellLayout::read(name.strip_prefix("cell ")?).ok(),
        };
        let explicit = spans.first().and_then(cell).is_some();
        let mut positions = vec![];
        while let Some((first, rest)) = spans.split_first() {
            if explicit && let Some(side) = cell(first) {
                positions.push(side);
                cells.push(Vec::new());
                *spans = rest;
            } else if explicit && first.kind == "display" {
                // A cell can contain several formula-only lines. A display
                // environment cannot be nested in a tabular or shortstack.
                let math = super::math::formula(&first.text)?;
                cells
                    .last_mut()
                    .ok_or("missing cell marker")?
                    .push(format!(r"$\displaystyle {math}$"));
                *spans = rest;
            } else if first.kind == "paragraph" {
                if !explicit {
                    cells.push(Vec::new());
                }
                *spans = rest;
                let cell = cells.last_mut().ok_or("missing cell marker")?;
                cell.push(match positions.last() {
                    Some(CellLayout::Ink(c)) => painted_cell(spans, index, *c)?,
                    _ => take_text(spans, index)?,
                });
            } else {
                break;
            }
            if cells.len() > columns.len() {
                return Err("extra table cell".into());
            }
        }
        let occupied = if explicit {
            positions.iter().map(|layout| layout.columns()).sum()
        } else {
            cells.len()
        };
        if occupied != columns.len() || cells.iter().any(Vec::is_empty) {
            return Err("edited table row has a different column count".into());
        }
        let before = Rule::read(before)?;
        if before != Rule::None {
            writeln!(out, "{}", rule(before)).unwrap();
        }
        let mut terminator = r" \\";
        let mut next = 0;
        for (i, lines) in cells.iter().enumerate() {
            if i > 0 {
                out.push_str(" & ");
            }
            let layout = positions.get(i).copied().unwrap_or_default();
            let start = next;
            next += layout.columns();
            let col = &columns[start];
            if let CellLayout::Span(count, side) = layout {
                // Internal rules belong to the column on their left.
                // Preserve the boundary before the first column only
                // once, even for adjacent multicolumn entries.
                let mut template = String::new();
                if start == 0 {
                    boundary(&mut template, spec, columns.len(), 0, mag, plain_tabular);
                }
                template.push(match side {
                    Alignment::Left => 'l',
                    Alignment::Center => 'c',
                    Alignment::Right => 'r',
                    Alignment::Justify => return Err("invalid table span alignment".into()),
                });
                boundary(&mut template, spec, columns.len(), next, mag, plain_tabular);
                let body = if lines.len() == 1 {
                    lines[0].clone()
                } else {
                    format!(r"\shortstack{{{}}}", lines.join(r" \\ "))
                };
                write!(out, r"\multicolumn{{{count}}}{{{template}}}{{{body}}}").unwrap();
                continue;
            }
            if let CellLayout::Ink([r, g, b]) = layout {
                write!(out, r"\color[RGB]{{{r},{g},{b}}}").unwrap();
            }
            if let CellLayout::Align(side) = layout
                && (col.width.is_some() || col.flexible)
            {
                out.push_str(match side {
                    Alignment::Left => r"\raggedright ",
                    Alignment::Center => r"\centering ",
                    Alignment::Right => r"\raggedleft ",
                    Alignment::Justify => return Err("invalid cell alignment".into()),
                });
                // Alignment declarations redefine \\ in the current cell.
                if i + 1 == cells.len() {
                    terminator = r" \tabularnewline";
                }
            }
            if let CellLayout::Stack(pos) = layout {
                let side = match pos {
                    Alignment::Left => 'l',
                    Alignment::Center => 'c',
                    Alignment::Right => 'r',
                    Alignment::Justify => return Err("invalid shortstack alignment".into()),
                };
                write!(out, "\\shortstack[{side}]{{{}}}", lines.join(r" \\ ")).unwrap();
            } else if lines.len() > 1 && col.width.is_none() && !col.flexible {
                write!(out, "\\shortstack{{{}}}", lines.join(r" \\ ")).unwrap();
            } else if native
                && lines.len() == 1
                && !lines[0].starts_with('[')
                && !lines[0].is_empty()
            {
                out.push_str(&lines[0]);
            } else {
                write!(out, "{{{}}}", lines.join(r"\par ")).unwrap();
            }
        }
        let (after, gap, space_after) = Rule::spacing(after)?;
        // array applies a positive \\[length] to the row strut, matching
        // the PDF layout. Without it a final p column can receive the
        // extra depth on its last line, even for an already tall row.
        index.table_array |= gap > 0. && columns.iter().any(|c| c.width.is_some());
        out.push_str(terminator);
        if gap != 0. {
            write!(out, "[{:.5}bp]", gap * spec.scale / mag).unwrap();
        }
        out.push('\n');
        if after != Rule::None {
            writeln!(out, "{}", rule(after)).unwrap();
        }
        if space_after != 0. {
            writeln!(
                out,
                r"\addlinespace[{:.5}bp]",
                space_after * spec.scale / mag
            )
            .unwrap();
        }
        rows += 1;
        if rows == spec.head {
            if matches!(placement, Placement::LongCaption(..)) {
                let head = out[header_start..].to_owned();
                out.push_str("\\endfirsthead\n");
                out.push_str(&head);
            }
            out.push_str("\\endhead\n");
        }
    }
    if spec.head >= rows {
        return Err("longtable header without data rows".into());
    }
    if spec.long.is_some() {
        out.push_str(r"\end{longtable}");
    } else if flexible {
        out.push_str(r"\end{tabularx}");
    } else {
        out.push_str(if spec.spread != 0 {
            r"\end{tabular*}"
        } else {
            r"\end{tabular}"
        });
        if spec.width != 0 {
            out.push_str("%\n}");
        }
        if boxed {
            out.push_str("%\n}");
        }
    }
    if plain {
        super::groups::end_object(&mut out, spans);
    } else if center {
        out.push_str("\n\\end{center}\n");
    } else {
        out.push_str("\\par\\endgroup\n");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::super::export;

    #[test]
    fn table_after_a_run_in_heading_starts_below_the_title() {
        let heading = concat!(
            "paragraph 1 \n\n|\nrunin-start 1 layout\nparagraph\n|Summary\n",
            "text 1 \n\n|Values\nrunin-end 1 \n\n|\n",
        );
        let table = concat!(
            "statement-end 1 layout\ntable 10 1 4000 8000 4000 l,r\n|\n",
            "statement-end 1 layout\nrow none none\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|One\nparagraph 1 \n\n|\ntext 1 \n\n|Two\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let centered = export(&format!("{heading}{table}")).unwrap();
        let (_, rest) = centered.split_once(r"\paragraph[Summary]{Values}").unwrap();
        assert!(rest.trim_start().starts_with(r"\begin{center}"), "{rest}");
        assert!(!rest.contains(r"\makebox"));
        assert!(rest.contains("\\end{tabular}\n\\end{center}"));

        let left = table.replace("table 10 1", "table 10 0");
        let bare = export(&format!("{heading}{left}")).unwrap();
        assert!(bare.contains(r"\leavevmode\par"), "{bare}");
        assert!(!bare.contains(r"\begin{center}"));
        let with_body = export(&format!("{heading}text 1 \n\n|First.\n{table}")).unwrap();
        assert!(!with_body.contains(r"\begin{center}"));
        assert!(!with_body.contains(r"\leavevmode"));
        assert!(with_body.contains(r"\makebox[\linewidth][c]"));
        let last = export(heading).unwrap();
        assert!(last.contains("\\paragraph[Summary]{Values}\n\\leavevmode"));
    }

    #[test]
    fn explicit_table_size_uses_ams_baseline_skip() {
        let input = concat!(
            "amsart 0 \n\n|11 letter 0 document left\n",
            "statement-end 1 layout\ntable measured 400 1 11 1 4 4 4 0.4 1 1 grid l,r\n|\n",
            "statement-end 1 layout\nrow none none\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Side\nparagraph 1 \n\n|\ntext 1 \n\n|Length\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let tex = export(input).unwrap();
        // A literal 11 pt uses a 13 pt strut even though the class
        // interprets \normalsize in the same document as 10.95 pt.
        assert!(tex.contains(r"\fontsize{10.95890bp}{12.95143bp}"), "{tex}");
    }

    #[test]
    fn spreading_uses_tabular_star_instead_of_scaling_the_text() {
        let input = concat!(
            "statement-end 1 layout\ntable measured 400 1 10 1 0 6 0 0.4 1 1 overlap l,l,l spread-100\n|\n",
            "statement-end 1 layout\nrow line line\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|One\nparagraph 1 \n\n|\ntext 1 \n\n|Two\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Three\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let body = export(input).unwrap();
        assert!(
            body.contains(r"\begin{tabular*}{\linewidth}{@{}l@{\extracolsep{\fill}}ll@{}}"),
            "{body}"
        );
        assert!(body.contains(r"\end{tabular*}"));
        assert!(!body.contains(r"\resizebox") && !body.contains(r"\makebox[\linewidth]"));
        let narrower = export(&input.replace("spread-100", "spread-80")).unwrap();
        assert!(narrower.contains(r"\begin{tabular*}{0.80\linewidth}"));
        assert!(narrower.contains(r"\makebox[\linewidth][c]"));
        for bad in [
            "spread-0",
            "spread-101",
            "spread-80 width-50",
            "spread-10 long-l",
        ] {
            assert!(export(&input.replace("spread-100", bad)).is_err());
        }
        assert!(export(&input.replace("l,l,l", "l,X,l")).is_err());
    }

    #[test]
    fn resized_table_keeps_editable_columns_and_blank_cells() {
        let input = concat!(
            "statement-end 1 layout\ntable measured 400 1 10 1 4 4 4 0.4 1 1 grid l,r width-100\n|\n",
            "statement-end 1 layout\nrow line none\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|One\nparagraph 1 \n\n|\ntext 1 \n\n|Two\n",
            "statement-end 1 layout\nrow none line\n|\n",
            "paragraph 1 \n\n|\nparagraph 1 \n\n|\ntext 1 \n\n|3.40\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let tex = export(input).unwrap();
        let body = tex.split_once(r"\begin{document}").unwrap().1;
        assert!(body.contains(r"\resizebox{\linewidth}{!}{%"));
        assert!(!body.contains(r"\makebox"));
        assert!(body.contains(r"\begin{tabular}{lr}"));
        assert!(body.contains(r"{} & {3.40}"));
        assert!(
            !body
                .split_once(r"\begin{tabular}")
                .unwrap()
                .1
                .split_once(r"\end{tabular}")
                .unwrap()
                .0
                .contains("\n\n")
        );
        let narrow = export(&input.replace("width-100", "width-85")).unwrap();
        assert!(narrow.contains(r"\makebox[\linewidth][c]"));
        assert!(narrow.contains(r"\resizebox{0.85\linewidth}{!}{%"));
        for bad in [
            "width-101",
            "width-0",
            "width-5 width-10",
            "width-80 long-c",
        ] {
            assert!(export(&input.replace("width-100", bad)).is_err());
        }
        assert!(export(&input.replace("l,r", "l,X")).is_err());
    }

    #[test]
    fn table_spans_consume_physical_columns_and_keep_each_edge_once() {
        let input = concat!(
            "amsart 0 \n\n|10 letter 0 document left\n",
            "statement-end 1 layout\ntable measured 400 1 10 0 4 4 4 0.4 1 1 grid |l,|r,|l,|r|\n|\n",
            "statement-end 1 layout\nrow none none\n|\n",
            "statement-end 1 layout\ncell span 2 left\n|\nparagraph 1 \n\n|\ntext 1 \n\n|A\n",
            "statement-end 1 layout\ncell span 2 center\n|\nparagraph 1 \n\n|\ntext 1 \n\n|B\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let tex = export(input).unwrap();
        assert!(
            tex.contains(r"\multicolumn{2}{|l|}{A} & \multicolumn{2}{c|}{B} \\"),
            "{tex}"
        );
        let open = export(&input.replace("|l,|r,|l,|r|", "l,|r,l,|r")).unwrap();
        assert!(
            open.contains(r"\multicolumn{2}{l}{A} & \multicolumn{2}{c}{B} \\"),
            "{open}"
        );
        for bad in ["0 left", "1 left", "3 left", "25 left", "2 other", "x left"] {
            assert!(export(&input.replace("2 left", bad)).is_err(), "{bad}");
        }
    }

    #[test]
    fn column_declarations_are_unique_and_validate_the_complete_argument() {
        let input = concat!(
            "amsart 0 \n\n|10 letter 0 document left\n",
            "statement-end 1 layout\ntable measured 400 1 10 0 4 4 4 0.4 1 1 grid l,r\n|\n",
            "statement-end 1 layout\ncolumn-style 2 9 #145ac8\n|\n",
            "statement-end 1 layout\nrow none none\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|A\ncolumn-separator 1 \n\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|B\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let tex = export(input).unwrap();
        assert_eq!(tex.matches(r"\color[RGB]{20,90,200}").count(), 1, "{tex}");
        for valid in ["2 0 #000000", "1 9 -"] {
            assert!(
                export(&input.replace("2 9 #145ac8", valid)).is_ok(),
                "{valid}"
            );
        }
        for bad in [
            "0 9 -",
            "3 9 -",
            "2 4 -",
            "2 49 -",
            "2 0 -",
            "2 9",
            "1 0 #ff0",
            "2 9 #00g0ff",
            "2 9 #001122x",
            "2 9 red",
            "2 9 #123456 extra",
            "2 9 -\n|\nstatement-end 1 layout\ncolumn-style 2 0 #123456",
        ] {
            assert!(export(&input.replace("2 9 #145ac8", bad)).is_err(), "{bad}");
        }
    }

    #[test]
    fn formula_only_lines_stay_inside_their_explicit_cell() {
        let input = concat!(
            "statement-end 1 layout\ntable 10 0 4000 8000 4000 l,r\n|\n",
            "statement-end 1 layout\nrow line line\n|\n",
            "statement-end 1 layout\ncell\n|\n",
            "display 1 \n\n|<mi>x</mi>\ndisplay 1 \n\n|<mi>y</mi>\n",
            "statement-end 1 layout\ncell\n|\nparagraph 1 \n\n|\ntext 1 \n\n|Right\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let tex = export(input).unwrap();
        assert!(
            tex.contains(r"\shortstack{$\displaystyle x$ \\ $\displaystyle y$} & {Right}"),
            "{tex}"
        );
    }

    #[test]
    fn paragraph_cell_alignment_ends_with_its_row() {
        let input = concat!(
            "amsart 0 \n\n|10 letter 0 document left\n",
            "statement-end 1 layout\ntable measured 400 1 10 0 4 4 4 0.4 1 1 grid 30%,120bp\n|\n",
            "statement-end 1 layout\nrow none none\n|\n",
            "statement-end 1 layout\ncell align left\n|\nparagraph 1 \n\n|\ntext 1 \n\n|Header\n",
            "statement-end 1 layout\ncell align center\n|\nparagraph 1 \n\n|\ntext 1 \n\n|Title\n",
            "statement-end 1 layout\nrow none none\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|One\nparagraph 1 \n\n|\ntext 1 \n\n|Two\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let tex = export(input).unwrap();
        assert!(
            tex.contains(r"\raggedright Header & \centering Title \tabularnewline"),
            "{tex}"
        );
        assert!(tex.contains(r"One & Two \\"), "{tex}");
        assert!(!tex.contains(r"\shortstack"), "{tex}");
        let plain = export(input.split_once("document left\n").unwrap().1).unwrap();
        assert!(
            plain.contains(r"\raggedright {Header} & \centering {Title} \tabularnewline"),
            "{plain}"
        );
        assert!(plain.contains(r"{One} & {Two} \\"), "{plain}");
        assert!(export(&input.replace("align center", "align custom")).is_err());
    }

    #[test]
    fn fixed_width_columns_load_array_without_a_flexible_column() {
        let input = concat!(
            "statement-end 1 layout\ntable measured 400 1 10 0 4 4 4 0.4 1 1 grid l:30%,r:80bp\n|\n",
            "statement-end 1 layout\nrow line line\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Left\nparagraph 1 \n\n|\ntext 1 \n\n|Right\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let tex = export(input).unwrap();
        let (packages, body) = tex.split_once(r"\begin{document}").unwrap();
        assert!(body.contains(r"\begin{tabular}"));
        assert!(body.contains(r">{\raggedright\arraybackslash}p{120.0000bp}"));
        assert!(body.contains(r">{\raggedleft\arraybackslash}p{80.0000bp}"));
        assert_eq!(packages.matches(r"\usepackage{array}").count(), 1);
        assert!(!packages.contains(r"\usepackage{tabularx}"));
    }

    #[test]
    fn article_longtable_respects_paragraph_depth_and_class_skips() {
        let input = concat!(
            "paper 1 layout\njs-v1 class=article xe=11 em=10.90909 zw=10 leading=13.55 indent=12 ",
            "left=50 top=60 width=400 height=630\n|595 842\n",
            "statement-end 1 layout\ntable measured 400 1 10 0 4 4 4 0.4 1 1 grid 22%,70% long-c\n|\n",
            "statement-end 1 layout\nrow none none:1.76\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|A\nparagraph 1 \n\n|\ntext 1 \n\n|Long text\n",
            "statement-end 1 layout\nrow none none\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|B\nparagraph 1 \n\n|\ntext 1 \n\n|Next row\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let tex = export(input).unwrap();
        assert!(tex.contains(r"\begin{longtable}[c]"), "{tex}");
        assert!(tex.contains(r"p{0.7\linewidth}"), "{tex}");
        assert!(tex.contains(r"\\[4.98"), "{tex}");
        assert_eq!(tex.matches(r"\usepackage{array}").count(), 1);
        assert!(!tex.contains(r"\LTpre") && !tex.contains(r"\LTpost"));
        // A negative amount is separate glue in both versions of tabular.
        let neg = export(&input.replace("none:1.76", "none:-1.76")).unwrap();
        assert!(!neg.contains(r"\usepackage{array}"));
    }

    #[test]
    fn longtable_keeps_its_own_caption_counter_and_placement() {
        let input = concat!(
            "paragraph 1 layout\nlong-caption\n|\nheading 1 texdoc-table\ntab-1\n|表\n",
            "text 1 layout\nlong-separator\n|: \ntext 1 \n\n|A&B\n",
            "statement-end 1 layout\ntable 10 0 4000 8000 4000 l,r long-c\n|\n",
            "statement-end 1 layout\nrow line line\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|左\nparagraph 1 \n\n|\ntext 1 \n\n|右\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        for a in ['l', 'c', 'r'] {
            let tex = export(&input.replace("long-c\n", &format!("long-{a}\n"))).unwrap();
            assert!(tex.contains(r"\usepackage{longtable}"), "{tex}");
            assert!(tex.contains(&format!(r"\begin{{longtable}}[{a}]")));
            assert!(tex.contains(r"\caption{A\&B}\label{tab-1}\\"), "{tex}");
            assert!(tex.contains(r"\end{longtable}"));
            assert!(!tex.contains(r"\captionof{"));
        }
        assert!(export(&input.replace("long-c\n", "long-v\n")).is_err());
        let measured = input.replace(
            "10 0 4000 8000 4000 l,r",
            "measured 400 1 10 0 4 4 4 0.4 1 1 grid l:30%,r:80bp",
        );
        let tex = export(&measured).unwrap();
        assert!(tex.contains(r">{\raggedright\arraybackslash}p{120.0000bp}"));
        assert!(tex.contains(r">{\raggedleft\arraybackslash}p{80.0000bp}"));
        let article = concat!(
            "paper 1 layout\njs-v1 class=article unit=10 em=10 zw=9.25 left=40 top=50 ",
            "width=430 height=620 leading=16 indent=10\n|550 800\n",
            "text 1 \n\n|表\nauto-ref 1 tex-number\n\n|tab-1\ntext 1 \n\n|は\n",
            "page 1 table\ntab-1\n|\ntext 1 \n\n|ページ。\n",
        );
        let tex = export(&format!("{article}{input}")).unwrap();
        assert!(tex.contains(r"表\CJKecglue{}\ref{tab-1}\CJKecglue{}は\CJKecglue{}\pageref{tab-1}\CJKecglue{}ページ。"));
        assert_eq!(tex.matches(r"\vrule height0pt depth0.111000em").count(), 2);
        assert!(tex.contains(r"\tablename\nobreak\CJKecglue\thetable"));
        let punctuated = article
            .replace("|表\n", "|（\n")
            .replace("|は\n", "|）、\n");
        let tex = export(&format!("{punctuated}{input}")).unwrap();
        assert!(tex.contains(r"（\ref{tab-1}）、\pageref{tab-1}\CJKecglue{}ページ。"));
        let without_caption = export(&input[input.find("statement-end").unwrap()..]).unwrap();
        assert!(without_caption.contains(r"\begin{longtable}[c]"));
        assert!(!without_caption.contains(r"\caption{"));
        let more = input.replace("long-c\n", "long-c:1\n").replace(
            "statement-end 1 layout\nendtable",
            concat!(
                "statement-end 1 layout\nrow none bottom\n|\n",
                "paragraph 1 \n\n|\ntext 1 \n\n|文\nparagraph 1 \n\n|\ntext 1 \n\n|章\n",
                "statement-end 1 layout\nendtable",
            ),
        );
        let tex = export(&more).unwrap();
        let (first, tail) = tex.split_once(r"\endfirsthead").unwrap();
        let (head, body) = tail.split_once(r"\endhead").unwrap();
        assert!(first.contains(r"\caption{") && first.contains("{左} & {右}"));
        assert!(head.contains("{左} & {右}") && !head.contains(r"\label"));
        assert!(body.contains("{文} & {章}") && !body.contains("{左}"));
        for n in ["0", "2", "65", "+", "1:1", "bad"] {
            assert!(export(&more.replace("long-c:1", &format!("long-c:{n}"))).is_err());
        }
    }

    #[test]
    fn flattened_table_separator_does_not_require_a_box_drawing_font() {
        let tex = export("text 1 \n\n|左　│　右\n").unwrap();
        assert!(!tex.contains('│'));
        assert!(tex.contains(r"\rule[-.2em]{.04em}{1em}"));
    }

    #[test]
    fn grouped_cell_paragraphs_and_rules_survive_export() {
        let input = concat!(
            "statement-end 1 layout\ntable 10 1 4000 8000 4000 l,p70000 grid 7 400 1000000 1200\n|\n",
            "statement-end 1 layout\nrow top bottom\n|\n",
            "statement-end 1 layout\ncell\n|\nparagraph 1 \n\n|\ntext 1 \n\n|A&B\n",
            "statement-end 1 layout\ncell\n|\nparagraph 1 \n\n|\ntext 1 \n\n|C\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|D\n",
            "statement-end 1 layout\nendtable\n|\n",
        );
        let tex = export(input).unwrap();
        assert!(tex.contains(r"\begin{tabular}") && tex.contains(r"\end{tabular}"));
        assert!(tex.contains(r"\toprule") && tex.contains(r"\bottomrule"));
        assert!(tex.contains(r"{A\&B} & {C\par D}"));
        for bad in ["l,p3000,c", "l", "l,c|\\input{a}"] {
            assert!(export(&input.replace("l,p70000", bad)).is_err());
        }
        assert!(export(&input.replace("endtable", "endgraph")).is_err());
    }
}
