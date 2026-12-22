//! Read the evaluated table structure. Only table dimensions, alignments
//! and rules accepted by the PDF reader can enter the LaTeX preamble.
use super::{Index, Span, Tex, take_text};
use std::fmt::Write;
use yu_core::typeset::pdf::mixed::{
    Alignment,
    japanese::imported::{self, Rule},
};

fn rule(value: Rule) -> &'static str {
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

pub(super) fn render(
    settings: &str,
    spans: &mut &[Span],
    index: &mut Index,
    (em, leading): (f32, f32),
) -> Tex {
    let (spec, columns) = imported::table(settings)?;
    let mut preamble = String::new();
    for i in 0..=columns.len() {
        let space = |n: f32| format!("@{{\\hspace{{{n:.5}bp}}}}");
        let (l, r) = if i == 0 {
            (0., spec.left)
        } else if i == columns.len() {
            (spec.right, 0.)
        } else {
            (spec.gap / 2., spec.gap / 2.)
        };
        // The array package reserves stroke width; ordinary tabular
        // overlaps the gutter instead. Divide the correction equally.
        if spec.bars & (1 << i) != 0 {
            let inset = if spec.advance { 0. } else { spec.stroke * 0.5 };
            write!(preamble, "{}|{}", space(l - inset), space(r - inset)).unwrap();
        } else {
            preamble.push_str(&space(l + r));
        }
        if let Some(col) = columns.get(i) {
            match col.align {
                Alignment::Left => preamble.push('l'),
                Alignment::Center => preamble.push('c'),
                Alignment::Right => preamble.push('r'),
                Alignment::Justify => write!(
                    preamble,
                    "p{{{:.4}bp}}",
                    col.width.ok_or("missing column width")?
                )
                .unwrap(),
            }
        }
    }
    let (size, pitch) = imported::dimensions(spec.size, em, leading);
    let size = size * spec.scale;
    let mut out = format!(
        r"
\par\begingroup
\linespread{{1}}\fontsize{{{size:.5}bp}}{{{:.5}bp}}\selectfont
\setlength{{\tabcolsep}}{{0pt}}
\renewcommand{{\arraystretch}}{{{:.4}}}
\setlength{{\arrayrulewidth}}{{{:.4}bp}}
\noindent",
        pitch * spec.scale,
        spec.stretch,
        spec.stroke
    );
    if spec.centered {
        out.push_str(r"\makebox[\linewidth][c]{");
    }
    writeln!(out, "\\begin{{tabular}}{{{preamble}}}").unwrap();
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
        let explicit = spans.first().and_then(signal) == Some("cell");
        while let Some((first, rest)) = spans.split_first() {
            if explicit && signal(first) == Some("cell") {
                cells.push(Vec::new());
                *spans = rest;
            } else if first.kind == "paragraph" {
                if !explicit {
                    cells.push(Vec::new());
                }
                *spans = rest;
                cells
                    .last_mut()
                    .ok_or("missing cell marker")?
                    .push(take_text(spans, index)?);
            } else {
                break;
            }
            if cells.len() > columns.len() {
                return Err("extra table cell".into());
            }
        }
        if cells.len() != columns.len() || cells.iter().any(Vec::is_empty) {
            return Err("edited table row has a different column count".into());
        }
        out.push_str(rule(Rule::read(before)?));
        out.push('\n');
        for (i, lines) in cells.iter().enumerate() {
            if i > 0 {
                out.push_str(" & ");
            }
            if lines.len() > 1 && columns[i].width.is_none() {
                write!(out, "\\shortstack{{{}}}", lines.join(r" \\ ")).unwrap();
            } else {
                write!(out, "{{{}}}", lines.join(r"\par ")).unwrap();
            }
        }
        writeln!(out, r" \\{}", rule(Rule::read(after)?)).unwrap();
        rows += 1;
    }
    out.push_str(r"\end{tabular}");
    if spec.centered {
        out.push('}');
    }
    out.push_str("\\par\\endgroup\n");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::super::export;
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
