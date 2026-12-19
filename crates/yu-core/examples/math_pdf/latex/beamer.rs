//! Beamer uses PDF points (bp) for the slide coordinates. Keep inline text,
//! equations, panels and the label index shared with the article writer.
mod exclusion;
use super::{Paper, Span, Tex, panels, take_text};
use exclusion::Rect;
use std::fmt::Write;

pub(super) fn assemble(paper: &mut Paper, mut spans: &[Span]) -> Result<(), String> {
    while let Some((first, tail)) = spans.split_first() {
        if first.kind != "slide-start" {
            return Err(format!("{} outside a slide", first.kind));
        }
        let (frame, rest) = split(tail, "slide-end")?;
        let (mut title, body) = split(frame, "slide-title-end")?;
        if title.first().is_some_and(|p| p.kind == "paragraph") {
            title = &title[1..];
        }
        let heading = take_text(&mut title, &mut paper.index)?;
        if !title.is_empty() {
            return Err("slide title must be one inline paragraph".into());
        }
        writeln!(
            paper.body,
            "\\begin{{frame}}[plain]\n\\frametitle{{{heading}}}"
        )
        .unwrap();
        render_frame(paper, body)?;
        paper.body.push_str("\\null\n\\end{frame}\n");
        spans = rest;
    }
    Ok(())
}

fn split<'a, 's>(
    spans: &'s [Span<'a>],
    end: &str,
) -> Result<(&'s [Span<'a>], &'s [Span<'a>]), String> {
    let i = spans
        .iter()
        .position(|s| s.kind == end)
        .ok_or_else(|| format!("missing {end}"))?;
    Ok((&spans[..i], &spans[i + 1..]))
}

fn render_frame(paper: &mut Paper, mut spans: &[Span]) -> Result<(), String> {
    let mut positions = Vec::new();
    let mut flow = String::new();
    let mut layers = String::new();
    while !spans.is_empty() {
        let i = spans
            .iter()
            .position(|s| s.kind == "place-start")
            .unwrap_or(spans.len());
        paragraphs(paper, &spans[..i], &mut flow)?;
        let Some((start, rest)) = spans[i..].split_first() else {
            break;
        };
        let rect = Rect::read(&start.text)?;
        let (content, rest) = split(rest, "place-end")?;
        let Rect {
            x,
            y,
            width,
            height,
            ..
        } = rect;
        writeln!(
            layers,
            "\\begin{{textblock*}}{{{width}bp}}({x}bp,{y}bp)\n\\yuPlace{{{height}}}{{%"
        )
        .unwrap();
        if let [panel] = content
            && matches!(panel.kind, "drawing" | "sketch" | "grid")
        {
            let graphics = panels::render(panel.kind, &panel.text)?;
            writeln!(layers, "\\centering\\noindent{graphics}\\par").unwrap();
        } else {
            layers.push_str(&block(paper, content)?);
        }
        layers.push_str("\n}\n\\end{textblock*}\n");
        positions.push(rect);
        spans = rest;
    }
    paper
        .body
        .push_str("\\begin{textblock*}{656bp}(32bp,32bp)\n");
    exclusion::windows(&positions, &mut paper.body);
    paper.body.push_str("\\yuStart\n");
    paper.body.push_str(&flow);
    paper.body.push_str("\\yuFinish\n\\end{textblock*}\n");
    paper.body.push_str(&layers);
    Ok(())
}

// A normal paragraph is shaped line by line. Keep a display, list or
// statement as one TeX object, using the available width at its start.
fn paragraphs(paper: &mut Paper, mut spans: &[Span], out: &mut String) -> Result<(), String> {
    while !spans.is_empty() {
        if spans[0].kind == "paragraph" && spans[0].text != "front" {
            spans = &spans[1..];
        }
        let text = take_text(&mut spans, &mut paper.index)?;
        if !text.trim().is_empty() {
            writeln!(out, "\\yuParagraph{{{}}}", text.trim()).unwrap();
        }
        if spans.is_empty() || (spans[0].kind == "paragraph" && spans[0].text != "front") {
            continue;
        }
        let mut depth = 0usize;
        let mut n = spans.len();
        for (i, span) in spans.iter().enumerate() {
            match span.kind {
                "heading" => depth += 1,
                "statement-end" => depth = depth.saturating_sub(1),
                "paragraph"
                    if i > 0
                        && depth == 0
                        && !spans
                            .get(i + 1)
                            .is_some_and(|s| s.kind == "numbered-caption") =>
                {
                    n = i;
                    break;
                }
                _ => (),
            }
        }
        let tex = block(paper, &spans[..n])?;
        writeln!(out, "\\yuBlock{{%\n{tex}\n}}").unwrap();
        spans = &spans[n..];
    }
    Ok(())
}

fn block(paper: &mut Paper, spans: &[Span]) -> Tex {
    for span in spans {
        if (span.kind == "paragraph" && span.text == "front")
            || matches!(
                span.kind,
                "division" | "section" | "outline" | "auto-outline"
            )
        {
            return Err(
                "article headings and front matter are not supported inside a slide".into(),
            );
        }
    }
    let start = paper.body.len();
    paper.assemble(spans)?;
    Ok(paper.body.split_off(start))
}

pub(super) fn preamble(ja: bool, engine: &str) -> String {
    let fonts = if ja {
        r"\usepackage{lmodern}
\usepackage{xeCJK}
\setCJKmainfont[BoldFont=HaranoAjiGothic-Medium.otf]{HaranoAjiMincho-Regular.otf}
\setCJKsansfont[BoldFont=HaranoAjiGothic-Medium.otf]{HaranoAjiMincho-Regular.otf}
\renewcommand{\figurename}{図}
\renewcommand{\tablename}{表}"
    } else {
        r"\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}"
    };
    format!(
        "% !TeX program = {engine}\n\\documentclass[aspectratio=169]{{beamer}}\n{fonts}\n{}",
        include_str!("beamer/layout.tex")
    )
}

#[cfg(test)]
mod tests;
