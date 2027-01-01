//! Beamer uses PDF points (bp) for the slide coordinates. Keep inline text,
//! equations, panels and the label index shared with the article writer.
mod continuation;
mod cover;
pub(super) use continuation::{paragraph_text, size_command};
mod exclusion;
mod layout;
mod placed;
use super::{Paper, Span, Tex, panels, take_text};
use exclusion::Rect;
pub(super) use layout::Layout;
use std::borrow::Cow;
use std::fmt::Write;

// The theme measures a title in its own panel. Keep the editable text
// in Beamer's \frametitle and paint \insertframetitle at that baseline.
// A title wrapped across several rows still needs its individual runs.
fn panel_heading<'a, 'b>(
    body: &'a [Span<'b>],
    heading: &mut String,
    paper: &mut Paper,
) -> Result<Cow<'a, [Span<'b>]>, String> {
    let Some(pos) = body
        .iter()
        .position(|s| s.kind == "place-start" && s.family == "frame-title")
    else {
        return Ok(Cow::Borrowed(body));
    };
    let (panel, _) = split(&body[pos + 1..], "place-end")?;
    let [head, first, ..] = panel else {
        return Ok(Cow::Borrowed(body));
    };
    let items = &panel[1..];
    if head.kind != "paragraph"
        || head.slide_tag().is_none()
        || head.lines.len() > 1
        || !matches!(first.kind, "text" | "inline")
        || !items
            .iter()
            .all(|s| matches!(s.kind, "text" | "inline" | "glue"))
    {
        return Ok(Cow::Borrowed(body));
    }
    let mut source = items.to_vec();
    for part in &mut source {
        if part.slide_style == first.slide_style {
            part.slide_style = None;
        }
    }
    let mut spans = source.as_slice();
    let mut index = paper.index.clone();
    let title = take_text(&mut spans, &mut index)?;
    if !spans.is_empty() || title.trim().is_empty() {
        return Ok(Cow::Borrowed(body));
    }
    *heading = title;
    paper.index = index;
    let mut result = body.to_vec();
    let at = pos + 2;
    result[at].kind = "text";
    result[at].family = "beamer-title";
    result.drain(at + 1..at + items.len());
    Ok(Cow::Owned(result))
}

fn frame_label(paper: &mut Paper, name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("empty slide label".into());
    }
    // A frame reference displays its number. The formatted frame title
    // is not a counter prefix like "Theorem" or "Lemma".
    let anchor = paper.index.label(name, "slide", "")?;
    writeln!(paper.body, "{anchor}").unwrap();
    Ok(())
}

pub(super) fn assemble(
    paper: &mut Paper,
    mut spans: &[Span],
    layout: Layout,
) -> Result<(), String> {
    paper.index.beamer = true;
    super::manual::slide_entries(spans, &mut paper.index)?;
    while let Some((first, tail)) = spans.split_first() {
        if first.kind != "slide-start" {
            return Err(format!("{} outside a slide", first.kind));
        }
        let (frame, rest) = split(tail, "slide-end")?;
        if matches!(
            first.text.trim_end_matches("-plain"),
            "appendix" | "restart" | "extra"
        ) {
            paper.body.push_str("\\appendix\n");
        }
        let frame = if let [section, rest @ ..] = frame
            && section.kind == "slide-section"
        {
            cover::section(paper, section)?;
            rest
        } else {
            frame
        };
        let (mut title, body) = split(frame, "slide-title-end")?;
        let placed_title = title.first().and_then(|s| match s.lines {
            [line] if s.stock.is_some() && line.em > 0. => Some(line),
            _ => None,
        });
        if title.first().is_some_and(|p| p.kind == "paragraph") {
            title = &title[1..];
        }
        let mut heading = take_text(&mut title, &mut paper.index)?;
        if !title.is_empty() {
            return Err("slide title must be one inline paragraph".into());
        }
        if let [marker, content @ ..] = body
            && matches!(marker.kind, "slide-flow" | "slide-source")
        {
            continuation::write(paper, layout, marker, &heading, content)?;
            spans = rest;
            continue;
        }
        let titled = if heading.is_empty() && placed_title.is_none() {
            panel_heading(body, &mut heading, paper)?
        } else {
            Cow::Borrowed(body)
        };
        let body = &*titled;
        paper.body.push_str(
            if layout.frames.numbered && !first.text.ends_with("-plain") {
                "\\begin{frame}\n"
            } else {
                "\\begin{frame}[plain]\n"
            },
        );
        if layout.frames.flowing {
            paper.body.push_str("\\setbeamertemplate{frametitle}{}\n");
        }
        writeln!(paper.body, "\\frametitle{{{heading}}}").unwrap();
        // The layout adapter may insert a marker before the label.
        // Frame labels belong to the first overlay whatever their position.
        let content;
        let body = if body.iter().any(|part| part.kind == "slide-label") {
            let mut kept = Vec::with_capacity(body.len());
            for part in body {
                if part.kind == "slide-label" {
                    frame_label(paper, &part.text)?;
                } else {
                    kept.push(part.clone());
                }
            }
            content = kept;
            content.as_slice()
        } else {
            body
        };
        let content;
        let mut notes = String::new();
        let body = if body.iter().any(|p| p.kind == "notes-start") {
            let mut kept = Vec::new();
            let mut spans = body;
            while let Some((part, tail)) = spans.split_first() {
                if part.kind == "notes-start" {
                    let (lines, rest) = split(tail, "notes-end")?;
                    let text = block(paper, lines)?;
                    writeln!(notes, r"\note{{{}}}", text.trim()).unwrap();
                    spans = rest;
                } else {
                    kept.push(part.clone());
                    spans = tail;
                }
            }
            content = kept;
            content.as_slice()
        } else {
            body
        };
        render_frame(
            paper,
            body,
            layout,
            placed_title,
            heading.trim().is_empty(),
            matches!(titled, Cow::Owned(_)),
        )?;
        paper.body.push_str(&notes);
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

fn render_frame(
    paper: &mut Paper,
    spans: &[Span],
    layout: Layout,
    title: Option<&super::SlideLine>,
    empty_heading: bool,
    title_panel: bool,
) -> Result<(), String> {
    let mut positions = Vec::new();
    let mut flow = String::new();
    let mut layers = String::new();
    let mut running = String::new();
    if let Some(spec) = spans
        .iter()
        .filter(|s| s.kind == "statement-end" && s.family == "layout")
        .find_map(|s| s.name.strip_prefix("slide-fill "))
    {
        let mut sheet = yu_core::typeset::pdf::mixed::Paragraph::default();
        sheet.set_slide_background(spec)?;
        let (width, height) = layout.sheet();
        for (w, h, [r, g, b]) in sheet.slide_background(width, height) {
            writeln!(paper.body, r"\yuPaint{{{w:.5}}}{{{h:.5}}}{{{r},{g},{b}}}").unwrap();
        }
    }
    if let Some(line) = title {
        let em = line.em * (72.27 / 72.);
        let face = if spans.iter().any(|p| {
            p.stock
                .is_some_and(|s| s.split_ascii_whitespace().nth(5) == Some("mincho"))
        }) {
            r"\yuMincho"
        } else {
            r"\yuStock"
        };
        writeln!(paper.body, r"\yuAt{{{:.3}}}{{{:.3}}}{{{:.3}}}{{l}}{{{em:.3}}}{{{face}\color[RGB]{{51,51,179}}\insertframetitle}}",line.x,line.baseline,line.width.max(0.01)).unwrap();
    }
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
        let mut overlay = Overlay {
            step: i,
            displays: Vec::new(),
        };
        render_step(
            paper,
            stage,
            &mut positions,
            &mut text,
            &mut objects,
            &mut overlay,
            (i > 0).then_some(&mut running),
            layout,
        )?;
        if text.is_empty() && objects.is_empty() && stage.len() != spans.len() {
            return Err("pause requires content between slide steps".into());
        }
        if i > 0 && !text.is_empty() && stage.iter().any(|s| s.kind == "display") {
            writeln!(flow, "\\uncover<{}->{{%\n{text}}}%", i + 1).unwrap();
        } else {
            append_step(&mut flow, i, &text);
        }
        overlay.append_layers(&mut layers, &objects);
        if end == spans.len() {
            break;
        }
        start = end + 1;
    }
    let mut layout = layout;
    // A font-free export has panel coordinates but no measured body rows.
    // Respect the head band supplied by the imported frame in this case.
    if flow.trim().is_empty()
        && title.is_none()
        && (empty_heading || title_panel)
        && layers.contains(r"\SlideText{")
    {
        paper.body.push_str(&layers);
        paper.body.push_str(&running);
        return Ok(());
    }
    let inset = spans.iter().filter_map(Span::slide_tag).find_map(|tag| {
        let mut f = tag.split_once(" flow ")?.1.split_ascii_whitespace();
        let first = f.next()?;
        let top = if first == "width" { f.nth(1)? } else { first };
        let top = top.parse::<u32>().ok()?.div_ceil(1000);
        (top > u32::from(layout.top) && top < u32::from(layout.page_height)).then_some(top as u16)
    });
    if let Some(top) = inset {
        layout.top = top;
    }
    writeln!(
        paper.body,
        "\\begin{{textblock*}}{{{}bp}}({}bp,{}bp)",
        layout.width(),
        layout.left,
        layout.top
    )
    .unwrap();
    if let Some(top) = inset {
        writeln!(paper.body, r"\def\yuInset{{{top}bp}}").unwrap();
    }
    exclusion::windows(&positions, &mut paper.body, layout);
    paper.body.push_str(
        if title.is_some() || title_panel || (inset.is_some() && empty_heading) {
            "\\yuFont\\setbox\\yuStack=\\vbox{}\n"
        } else {
            "\\yuStart\n"
        },
    );
    paper.body.push_str(&flow);
    paper.body.push_str("\\yuFinish\n\\end{textblock*}\n");
    paper.body.push_str(&layers);
    paper.body.push_str(&running);
    Ok(())
}

// A display contributes to equation counters and .aux labels even
// before it is shown. textpos builds an independent box, so put
// \uncover inside that box. Keep \only for the other measured layers.
#[derive(Default)]
struct Overlay {
    step: usize,
    displays: Vec<std::ops::Range<usize>>,
}
impl Overlay {
    fn append_layers(&self, out: &mut String, part: &str) {
        let mut start = 0;
        for display in &self.displays {
            append_step(out, self.step, &part[start..display.start]);
            out.push_str(&part[display.clone()]);
            start = display.end;
        }
        append_step(out, self.step, &part[start..]);
    }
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
    overlay: &mut Overlay,
    mut running: Option<&mut String>,
    layout: Layout,
) -> Result<(), String> {
    while !spans.is_empty() {
        let i = spans
            .iter()
            .position(|s| s.kind == "place-start")
            .unwrap_or(spans.len());
        let mut body = &spans[..i];
        let background = body.last().is_some_and(|s| {
            s.family == "layout" && s.kind == "statement-end" && s.name.starts_with("slide-fill ")
        });
        // A table of measured row origins is insufficient to position a
        // frame around several paragraphs. Keep the whole flow as TeX in
        // that case, including paragraphs before and after the frame.
        let framed = body.iter().any(|s| {
            s.kind == "statement-end"
                && s.family == "layout"
                && s.name.starts_with("callout begin ")
        });
        while let Some(first) = body.first() {
            if first.kind == "statement-end"
                && first.family == "layout"
                && (first.name.starts_with("slide-fill ") || first.name.starts_with("beamer-v1 "))
            {
                body = &body[1..];
                continue;
            }
            if framed {
                if !placed::framed(paper, body, layers, overlay)? {
                    paragraphs(paper, body, flow)?;
                }
                break;
            }
            if let Some(n) = placed::write_table(paper, body, layers)? {
                body = &body[n..];
                continue;
            }
            let n = body
                .iter()
                .skip(1)
                .position(|s| matches!(s.kind, "paragraph" | "display" | "drawing" | "graphic"))
                .map_or(body.len(), |k| k + 1);
            if first.slide_tag().is_some()
                && placed::write(paper, &body[..n], None, layers, overlay)?
            {
                body = &body[n..];
            } else {
                let next = body[1..]
                    .iter()
                    .position(|s| s.slide_tag().is_some())
                    .map_or(body.len(), |k| k + 1);
                paragraphs(paper, &body[..next], flow)?;
                body = &body[next..];
            }
        }
        let Some((start, rest)) = spans[i..].split_first() else {
            break;
        };
        let rect = Rect::read(&start.text, layout)?;
        let (content, rest) = split(rest, "place-end")?;
        let strip = content
            .first()
            .and_then(Span::slide_tag)
            .is_some_and(|s| s.contains(" strip "));
        let out = if strip {
            running.as_deref_mut().unwrap_or(&mut *layers)
        } else {
            &mut *layers
        };
        if let [shape] = content {
            use super::super::scene::viewport;
            if shape.kind == "slide-rect" {
                let ([x, y, w, h], [r, g, b]) = viewport::rectangle(&shape.text)?;
                writeln!(
                    out,
                    r"\yuBand{{{x:.3}}}{{{y:.3}}}{{{w:.3}}}{{{h:.3}}}{{{r},{g},{b}}}"
                )
                .unwrap();
                spans = rest;
                continue;
            }
            if shape.kind == "slide-picture" {
                let (v, name) = viewport::Viewport::parse(&shape.text)?;
                let [x, y, w, h] = v.rect;
                writeln!(out, r"\begin{{textblock*}}{{{w:.3}bp}}({x:.3}bp,{y:.3}bp)%").unwrap();
                let figure = if v.bottom {
                    format!(
                        r"\vbox to {h:.3}bp{{\vss\hbox to {w:.3}bp{{\hss\includegraphics[width={w:.3}bp,height={h:.3}bp,keepaspectratio]{{{name}}}\hss}}}}"
                    )
                } else if v.trim == [0.; 4] {
                    format!(r"\includegraphics[width={w:.3}bp,height={h:.3}bp]{{{name}}}")
                } else {
                    // Scaling an arbitrary 100 bp box before clipping
                    // amplifies graphicx rounding on high-DPI figures.
                    // Use one bp per source pixel whenever the host has
                    // supplied its dimensions for this revision.
                    let (iw, ih) = paper.media.get(name).copied().unwrap_or((100, 100));
                    let edge = |ratio: f32, pixels: u32| {
                        let n = f64::from(pixels) * f64::from(ratio);
                        // The wire format has six decimal places. Recover
                        // exact pixel boundaries, keeping fractional cuts.
                        if (n - n.round()).abs() <= f64::from(pixels) * 0.00000055 {
                            n.round()
                        } else {
                            n
                        }
                    };
                    let [l, t, r, b] = v.trim;
                    let (l, t, r, b) = (edge(l, iw), edge(t, ih), edge(r, iw), edge(b, ih));
                    format!(
                        r"\resizebox{{{w:.3}bp}}{{{h:.3}bp}}{{\clipbox{{{l:.4}bp {b:.4}bp {r:.4}bp {t:.4}bp}}{{\includegraphics[width={iw}bp,height={ih}bp]{{{name}}}}}}}"
                    )
                };
                writeln!(
                    out,
                    "\\nointerlineskip\\hbox{{{figure}}}%\n\\end{{textblock*}}"
                )
                .unwrap();
                spans = rest;
                continue;
            }
        }
        let mut always = Overlay::default();
        let reveal = if strip { &mut always } else { &mut *overlay };
        if placed::panel(paper, content, rect, out, reveal)? {
            positions.push(rect);
            spans = rest;
            continue;
        }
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
                return Err("expected a sibling PNG, JPEG or one-page PDF filename".into());
            }
            // Keep the checked basename relative to the TeX build directory.
            // Only the image dimensions are fitted; wrapping uses the whole panel.
            writeln!(layers, r"\vbox to {height}bp{{\vss\hbox to {width}bp{{\hss\includegraphics[width={width}bp,height={height}bp,keepaspectratio]{{{name}}}\hss}}\vss}}%").unwrap();
        } else if content.iter().any(|s| s.kind == "slide-image") {
            return Err("image requires its own placed rectangle".into());
        } else if let [panel] = content
            && x == 0
            && y == 0
            && panel.kind == "drawing"
            && let Some(unit) = panel.slide_size.filter(|v| (1..=72).contains(v))
            && (background
                || width == layout.page_width
                    && height == layout.page_height
                    && panels::covers_sheet(&panel.text, unit, width, height))
        {
            let graphics = panels::render_with_unit(panel.kind, &panel.text, Some(unit))?;
            writeln!(layers, r"\nointerlineskip\hbox{{{graphics}}}").unwrap();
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
        let mut frames = 0usize;
        let mut n = spans.len();
        for (i, span) in spans.iter().enumerate() {
            match span.kind {
                "heading" => depth += 1,
                "statement-end"
                    if span.family == "layout" && span.name.starts_with("callout begin ") =>
                {
                    frames += 1
                }
                "statement-end" if span.family == "layout" && span.name == "callout end" => {
                    frames = frames.saturating_sub(1)
                }
                "statement-end" if span.family != "layout" || span.name == "after-statement" => {
                    depth = depth.saturating_sub(1)
                }
                "paragraph"
                    if i > 0
                        && depth == 0
                        && frames == 0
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

pub(super) fn preamble(ja: bool, engine: &str, layout: Layout, body: &str) -> String {
    // Even a slide currently containing only Latin letters can have an
    // explicit OpenType family. It sets the quad for the whole frame.
    let japanese = layout.frames.japanese;
    let ja = ja || (layout.frames.flowing && japanese.opentype());
    let tables = body.contains(r"\begin{tabular");
    let positioned = (tables && !layout.frames.only_flow) || body.contains(r"\yuAt{");
    let labels = body.contains(r"\SlideText{");
    if labels
        && !positioned
        && !body.contains(r"\yuStart")
        && !body.contains(r"\yuFont")
        && !body.contains(r"\yuPlace{")
    {
        // A deck of picture frames needs neither the flow compositor nor
        // article macros. Match the LuaTeX-ja font and glue model directly.
        let stock = layout.paper_setup(false);
        let clip = if body.contains(r"\clipbox{") {
            r"\usepackage{trimclip}"
        } else {
            ""
        };
        return format!(
            "% !TeX program = lualatex\n{stock}\n{clip}\n{}\n{}\n",
            include_str!("beamer/picture.tex"),
            include_str!("beamer/label.tex")
        );
    }
    let font = if ja {
        r#"\IfFontExistsTF{TeX Gyre Heros}
  {\newfontfamily\SlideSans[Ligatures=TeX]{TeX Gyre Heros}}
  {\let\SlideSans\sffamily}
\newCJKfontfamily\SlideJapanese[Scale=0.962216,BoldFont=HaranoAjiGothic-Bold.otf]{HaranoAjiGothic-Regular.otf}
\xeCJKDeclareCharClass{CJK}{"2460 -> "2473}
\newcommand{\SlideFamily}{\SlideSans\SlideJapanese\xeCJKsetup{CJKglue={},CJKecglue={},CJKspace=true,PunctStyle=plain}}"#
    } else {
        r"\IfFileExists{tgheros.sty}{\usepackage{tgheros}}{}
\let\SlideFamily\sffamily"
    };
    let helpers = if labels {
        format!("{font}\n{}", include_str!("beamer/label.tex"))
    } else {
        String::new()
    };
    // luaotfload gives sans math letters their italic corrections. XeTeX
    // uses just the advances, moving entire alignment columns. Use the
    // original font stack for LuaTeX-ja slides with that face throughout.
    let lua = ja && positioned && !labels && !layout.frames.flowing && layout.lua_sans();
    // upLaTeX owns the Japanese metrics and inter-script glue of pTeX
    // frames. Placed content and explicit OpenType faces need their own
    // font commands and must keep the corresponding engine.
    let up = !positioned && !labels && layout.ptex_frames();
    let engine = if up {
        "uplatex"
    } else if lua {
        "lualatex"
    } else if ja {
        "xelatex"
    } else {
        engine
    };
    let fonts = if up {
        r"\usepackage{pxjahyper}
\renewcommand{\figurename}{図}
\renewcommand{\tablename}{表}"
    } else if lua {
        include_str!("beamer/placed_lua.tex")
    } else if ja {
        r"\usepackage{lmodern}
\usepackage{xeCJK}
\setCJKmainfont[BoldFont=HaranoAjiGothic-Medium.otf]{HaranoAjiMincho-Regular.otf}
\setCJKsansfont[BoldFont=HaranoAjiGothic-Medium.otf]{HaranoAjiMincho-Regular.otf}
\setCJKmonofont[BoldFont=HaranoAjiGothic-Medium.otf]{HaranoAjiGothic-Medium.otf}
\renewcommand{\figurename}{図}
\renewcommand{\tablename}{表}"
    } else if (positioned || layout.stock_sans())
        && body.is_ascii()
        && !body.contains(r"\textbackslash")
        && !body.contains(r"\textbar")
        && !body.contains(r"\textless")
        && !body.contains(r"\textgreater")
    {
        // The native Latin widths use the OT1 Computer Modern TFM pairs.
        // T1 Latin Modern adds kerns (e.g. T-w) even to plain ASCII.
        r"\usepackage[utf8]{inputenc}"
    } else {
        r"\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}"
    };
    let clip = if body.contains(r"\clipbox{") {
        r"\usepackage{trimclip}"
    } else {
        ""
    };
    let tables = if tables && !layout.frames.plain_tables {
        "\\usepackage{array,tabularx}\n"
    } else {
        ""
    };
    let placed = if !positioned || lua {
        ""
    } else if ja {
        include_str!("beamer/placed.tex")
    } else {
        r"\let\yuGothic\sffamily\let\yuIpa\sffamily\let\yuLatin\sffamily\let\yuStock\sffamily\let\yuMincho\sffamily\let\yuLatinMincho\sffamily\let\yuLatinFull\sffamily\let\yuHeros\sffamily"
    };
    let mut setup = if layout.frames.only_flow {
        layout.paper_setup(up)
    } else {
        layout.setup()
    };
    let mut macros = include_str!("beamer/layout.tex").to_owned();
    if layout.frames.only_flow {
        macros = r"\usepackage{amsmath,amssymb,mathtools,bm}
\usepackage{graphicx,booktabs,tikz}
\hypersetup{hidelinks}
\setbeamertemplate{navigation symbols}{}
\setbeamertemplate{caption}[numbered]"
            .into();
    } else if layout.frames.flowing {
        // Placed titles use \insertframetitle directly. Restore the native
        // template on flowing frames and scope the suppression to the rest.
        macros = macros.replace(r"\setbeamertemplate{frametitle}{}", "");
    }
    setup.push_str(&layout.frame_setup());
    // lmodern overrides fontspec's assignment of italic math letters.
    // Keep XeTeX's CM operators and the selected, unscaled Termes variables.
    let fonts = if ja && !lua && layout.termes() {
        fonts
            .strip_prefix("\\usepackage{lmodern}\n")
            .unwrap_or(fonts)
    } else {
        fonts
    };
    let fonts = if ja && !up && layout.frames.flowing {
        let mut settings = fonts.replace(r"\setCJKsansfont[", r"\setCJKsansfont[Scale=0.962216,");
        if japanese == layout::Japanese::Medium {
            settings =
                settings.replace("HaranoAjiMincho-Regular.otf", "HaranoAjiGothic-Medium.otf");
        }
        if japanese == layout::Japanese::Ptex {
            settings.push_str("\n\\xeCJKsetup{CJKspace=true,CJKecglue=\\hskip .25em\\relax}");
        }
        settings
    } else {
        fonts.to_owned()
    };
    let math = layout.math_setup(ja && !lua && !up);
    let packages = format!("{tables}{macros}");
    let sections = [&setup[..], &fonts, clip, &packages, placed, &helpers, math];
    let mut preamble = format!("% !TeX program = {engine}\n");
    for section in sections {
        if !section.is_empty() || !layout.stock_frames() {
            writeln!(preamble, "{section}").unwrap();
        }
    }
    preamble
}

#[cfg(test)]
mod tests;
