//! Beamer uses PDF points (bp) for the slide coordinates. Keep inline text,
//! equations, panels and the label index shared with the article writer.
mod exclusion;
mod layout;
use super::{Paper, Span, Tex, panels, take_text};
use exclusion::Rect;
pub(super) use layout::Layout;
use std::fmt::Write;

pub(super) fn assemble(
    paper: &mut Paper,
    mut spans: &[Span],
    layout: Layout,
) -> Result<(), String> {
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
        // The layout adapter may insert a marker before the label.
        // Frame labels belong to the first overlay whatever their position.
        let content;
        let body = if body.iter().any(|part| part.kind == "slide-label") {
            let mut kept = Vec::with_capacity(body.len());
            for part in body {
                if part.kind == "slide-label" {
                    if part.text.is_empty() {
                        return Err("empty slide label".into());
                    }
                    let anchor = paper.index.label(&part.text, "slide", "")?;
                    writeln!(paper.body, "{anchor}").unwrap();
                } else {
                    kept.push(part.clone());
                }
            }
            content = kept;
            content.as_slice()
        } else {
            body
        };
        render_frame(paper, body, layout)?;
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

fn render_frame(paper: &mut Paper, spans: &[Span], layout: Layout) -> Result<(), String> {
    let mut positions = Vec::new();
    let mut flow = String::new();
    let mut layers = String::new();
    // Exclusions always describe the completed frame. Only append new
    // flow paragraphs and independent text blocks on successive overlays.
    let mut placed = false;
    let mut steps = spans.iter().enumerate().filter_map(|(i, s)| {
        match s.kind {
            "place-start" => placed = true,
            "place-end" => placed = false,
            "slide-pause" => return Some((i, placed)),
            _ => {}
        }
        None
    });
    let mut start = 0;
    for i in 0.. {
        let (end, inside) = steps.next().unwrap_or((spans.len(), false));
        if inside {
            return Err("pause requires content between slide steps".into());
        }
        let stage = &spans[start..end];
        let mut text = String::new();
        let mut objects = String::new();
        render_step(
            paper,
            stage,
            &mut positions,
            &mut text,
            &mut objects,
            layout,
        )?;
        if text.is_empty() && objects.is_empty() && stage.len() != spans.len() {
            return Err("pause requires content between slide steps".into());
        }
        append_step(&mut flow, i, &text);
        append_step(&mut layers, i, &objects);
        if end == spans.len() {
            break;
        }
        start = end + 1;
    }
    writeln!(
        paper.body,
        "\\begin{{textblock*}}{{{}bp}}({}bp,{}bp)",
        layout.width(),
        layout.left,
        layout.top
    )
    .unwrap();
    exclusion::windows(&positions, &mut paper.body, layout);
    paper.body.push_str("\\yuStart\n");
    paper.body.push_str(&flow);
    paper.body.push_str("\\yuFinish\n\\end{textblock*}\n");
    paper.body.push_str(&layers);
    Ok(())
}

fn append_step(out: &mut String, step: usize, part: &str) {
    if step == 0 {
        out.push_str(part);
    } else if !part.is_empty() {
        writeln!(out, "\\only<{}->{{%\n{part}}}%", step + 1).unwrap();
    }
}

fn render_step(
    paper: &mut Paper,
    mut spans: &[Span],
    positions: &mut Vec<Rect>,
    flow: &mut String,
    layers: &mut String,
    layout: Layout,
) -> Result<(), String> {
    while !spans.is_empty() {
        let i = spans
            .iter()
            .position(|s| s.kind == "place-start")
            .unwrap_or(spans.len());
        paragraphs(paper, &spans[..i], flow)?;
        let Some((start, rest)) = spans[i..].split_first() else {
            break;
        };
        let rect = Rect::read(&start.text, layout)?;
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
            && panel.kind == "slide-image"
        {
            let name = &panel.text;
            if !super::super::scene::valid_image_name(name) {
                return Err("expected a sibling PNG or JPEG filename".into());
            }
            // Keep the checked basename relative to the TeX build directory.
            // Only the image dimensions are fitted; wrapping uses the whole panel.
            writeln!(layers, r"\vbox to {height}bp{{\vss\hbox to {width}bp{{\hss\includegraphics[width={width}bp,height={height}bp,keepaspectratio]{{{name}}}\hss}}\vss}}%").unwrap();
        } else if content.iter().any(|s| s.kind == "slide-image") {
            return Err("image requires its own placed rectangle".into());
        } else if let [panel] = content
            && matches!(panel.kind, "drawing" | "sketch" | "grid")
        {
            let graphics = panels::render(panel.kind, &panel.text)?;
            writeln!(layers, "\\centering\\noindent{graphics}\\par").unwrap();
        } else {
            if let Some(first) = content.first() {
                font(layers, first.slide_size);
            }
            layers.push_str(&block(paper, content)?);
        }
        layers.push_str("\n}\n\\end{textblock*}\n");
        positions.push(rect);
        spans = rest;
    }
    Ok(())
}

// Select the strut before measuring windows, not just inside the text box.
fn font(out: &mut String, size: Option<u16>) {
    if let Some(size) = size {
        if let Some(pitch) = super::super::scene::slides::beamer_pitch(size as f32) {
            writeln!(
                out,
                "\\fontsize{{{size}bp}}{{{}bp}}\\selectfont%",
                pitch.get() as f32 / 1000.
            )
            .unwrap();
        } else {
            out.push_str("\\yuTextSize%\n");
        }
    }
}

// A normal paragraph is shaped line by line. Keep a display, list or
// statement as one TeX object, using the available width at its start.
fn paragraphs(paper: &mut Paper, mut spans: &[Span], out: &mut String) -> Result<(), String> {
    while !spans.is_empty() {
        font(out, spans[0].slide_size);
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

pub(super) fn preamble(ja: bool, engine: &str, layout: Layout) -> String {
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
        "% !TeX program = {engine}\n{}\n{fonts}\n{}",
        layout.setup(),
        include_str!("beamer/layout.tex")
    )
}

#[cfg(test)]
mod tests;
