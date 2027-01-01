//! Keep placed Beamer paragraphs as editable text. The editor supplies the
//! final row origins of the accepted revision, including its column layout.
//! A font-free export can still use explicit panel baselines from slide-v1.
mod table;
use super::super::{SlideLine, inline_body, inline_fragment, math};
use super::{Overlay, Paper, Rect, Span};
use std::fmt::Write;
pub(super) use table::write_table;

struct Style {
    face: &'static str,
    bold: bool,
    em: f32,
    flow: bool,
    heading: bool,
    baseline: f32,
    dx: f32,
    align: &'static str,
}

fn size(n: usize) -> f32 {
    match n {
        11 => 10.95,
        14 => 14.4,
        17 => 17.28,
        21 => 20.74,
        22 | 25 => 24.88,
        _ => n.clamp(1, 72) as f32,
    }
}

impl Style {
    fn read(span: &Span) -> Option<Self> {
        if let Some(tag) = span.stock {
            let em = span.lines.first()?.em * (72.27 / 72.);
            if !(1.0..=72.0).contains(&em) {
                return None;
            }
            return Some(Self {
                face: if tag.split_ascii_whitespace().nth(5) == Some("mincho") {
                    r"\yuMincho"
                } else {
                    r"\yuStock"
                },
                bold: false,
                em,
                flow: false,
                heading: false,
                baseline: 0.,
                dx: 0.,
                align: "l",
            });
        }
        let mut f = span.slide_tag()?.split_ascii_whitespace();
        let raw = f.next()?;
        let mincho = raw.starts_with("mincho-");
        let full = raw.starts_with("full-");
        let raw = raw
            .strip_prefix("medium-")
            .or_else(|| raw.strip_prefix("mincho-"))
            .or_else(|| raw.strip_prefix("full-"))
            .unwrap_or(raw);
        let name = ["-sansmath", "-serifmath", "-newtx", "-termes"]
            .iter()
            .find_map(|end| raw.strip_suffix(end))
            .unwrap_or(raw);
        let face = match name {
            "ja" | "ja-bold" if mincho => r"\yuMincho",
            "ja-latin" | "ja-latin-bold" if mincho => r"\yuLatinMincho",
            "ja" | "ja-bold" if full => r"\yuStock",
            "ja-latin" | "ja-latin-bold" if full => r"\yuLatinFull",
            "heros" | "bold" if full => r"\yuHeros",
            "ipa" => r"\yuIpa",
            "ja" | "ja-bold" | "heros" | "bold" => r"\yuGothic",
            "ja-latin" | "ja-latin-bold" => r"\yuLatin",
            "roman" => r"\rmfamily",
            "sans" | "sans-bold" => r"\sffamily",
            _ => return None,
        };
        let em = f
            .next()?
            .parse::<u32>()
            .ok()
            .filter(|e| (1000..=72000).contains(e))?;
        let _pitch = f.next()?.parse::<u32>().ok()?;
        let dx = f.next()?.parse::<i32>().ok().filter(|x| {
            (-1000..=120000).contains(x)
                || (span.slide_tag().is_some_and(|s| s.contains(" label "))
                    && (0..=2_000_000).contains(x))
        })?;
        let baseline = f.next()?.parse::<u32>().ok().filter(|y| *y <= 2_000_000)?;
        let align = match f.next().unwrap_or("left") {
            "left" => "l",
            "center" => "c",
            "right" => "r",
            _ => return None,
        };
        let flow = f.next() == Some("flow");
        let side = f.clone().nth(8);
        let heading = flow && matches!(side, Some("h" | "H" | "T" | "N"));
        Some(Self {
            face,
            bold: name.ends_with("bold"),
            em: if heading && side == Some("N") {
                size(em as usize / 1000)
            } else if heading {
                match em {
                    8000 | 9000 => 10.,
                    12000 => 14.4,
                    _ => 12.,
                }
            } else {
                em as f32 / 1000.
            },
            flow,
            heading,
            baseline: baseline as f32 / 1000.,
            dx: dx as f32 / 1000.,
            align,
        })
    }
    fn text_size(&self, span: &Span) -> f32 {
        if let Some(n) = span.points {
            return n.size;
        }
        if self.flow && !self.heading {
            if let Some((n, _)) = span.slide_style {
                return size(n);
            }
            if let Some(n) = span.slide_size {
                return size(n as usize);
            }
            if self.em == 11. {
                return 10.95;
            }
        }
        self.em
    }
}

fn styled(out: &mut String, style: &Style, part: &Span, text: &str) {
    if text.is_empty() {
        return;
    }
    let size = style.text_size(part);
    let [r, g, b] = part.slide_style.map_or([0; 3], |v| v.1);
    let weight = if style.bold { r"\bfseries" } else { "" };
    // \color ends with \ignorespaces. Keep the space that the layout
    // attributed to the Latin run of a mixed-script heading.
    let start = if text.starts_with(' ') { "{}" } else { "" };
    write!(out,r"{{{}\fontsize{{{size:.3}pt}}{{{size:.3}pt}}\selectfont{weight}\color[RGB]{{{r},{g},{b}}}{start}{text}}}",style.face).unwrap();
}

struct Piece<'a> {
    part: Span<'a>,
    split_address: bool,
    origin: Option<f32>,
    rules: Vec<&'static str>,
}

fn length(part: &Span, line: &SlideLine, start: usize) -> Option<usize> {
    match part.kind {
        "text" if !part.family.starts_with("tex-missing-") => Some(part.text.len()),
        // The row baselines already include \vadjust, which consumes
        // neither a glyph nor a placeholder in the measured text.
        "glue" if super::super::super::scene::after_line(&part.text).is_some() => Some(0),
        "glue" => Some('\u{fffc}'.len_utf8()),
        "inline" => {
            // The line breaker represents one formula with several adjacent
            // objects at operator boundaries. Keep the whole expression in
            // TeX and resume the following text at its measured byte offset.
            let step = '\u{fffc}'.len_utf8();
            let mut end = start.checked_add(step)?;
            let i = line.inline_cuts.partition_point(|&byte| byte < end);
            for &byte in &line.inline_cuts[i..] {
                if byte != end {
                    break;
                }
                end = end.checked_add(step)?;
            }
            Some(end - start)
        }
        "auto-ref" | "ref" | "prefix-ref" | "page" | "citation" => {
            // \eqref writes both parentheses, even though the clickable
            // range starts one byte later and excludes the closing one.
            let parens = usize::from(part.kind == "auto-ref" && part.family == "tex-paren");
            let first = start.checked_add(parens)?;
            let i = line
                .references
                .binary_search_by_key(&first, |r| r.start)
                .ok()?;
            let length = line.references[i].len();
            (length != 0).then_some(length + 2 * parens)
        }
        _ => None,
    }
}

fn anchor(line: &SlideLine, start: usize) -> Option<f32> {
    let i = line.anchors.binary_search_by_key(&start, |p| p.0).ok()?;
    let x = line.anchors[i].1;
    (x.is_finite() && x >= 0. && x <= line.width + 0.001).then_some(x)
}

fn piece<'a>(part: &Span<'a>, text: &str) -> Span<'a> {
    Span {
        text: text.to_owned(),
        kind: part.kind,
        lines: part.lines,
        stock: part.stock,
        slide_style: part.slide_style,
        slide_size: part.slide_size,
        article_size: part.article_size,
        article_ink: part.article_ink,
        points: part.points,
        family: part.family,
        level: part.level,
        name: part.name,
        english: part.english.clone(),
    }
}

// An isolated relation or binary operator has one slot of its own
// between the slots for its operands. A reference PDF can break on
// either side. Only split at complete top-level MathML nodes and only
// when the entire sequence agrees with the measured number of slots.
fn inline_piece(xml: &str, bytes: usize, start: usize, end: usize) -> Option<String> {
    let step = '\u{fffc}'.len_utf8();
    if start >= end || end > bytes || ![bytes, start, end].iter().all(|n| n.is_multiple_of(step)) {
        return None;
    }
    xml.strip_prefix("<mrow>")?.strip_suffix("</mrow>")?;
    let doc = roxmltree::Document::parse(xml).ok()?;
    let root = doc.root_element();
    let mut edges = vec!["<mrow>".len()];
    let mut operand = false;
    for child in root.children().filter(|n| n.is_element()) {
        // Inline division and punctuation are ordinary or punctuation
        // atoms in tex_atom. They stay in the operand, even though
        // MathML writes them as operators.
        if !child.has_tag_name("mo")
            || matches!(
                child.text(),
                Some("/" | "," | ";" | "!" | "∂" | "∇" | "…" | "⋯")
            )
        {
            operand = true;
        } else if operand
            && child.attributes().len() == 0
            && child.text()?.chars().count() == 1
            && !matches!(
                child.text()?,
                "(" | ")" | "[" | "]" | "{" | "}" | "|" | "‖" | "⟨" | "⟩"
            )
        {
            let op = child.range();
            edges.extend([op.start, op.end]);
            operand = false;
        } else {
            return None;
        }
    }
    if !operand || edges.len() < 3 || bytes / step != edges.len() {
        return None;
    }
    edges.push(xml.len() - "</mrow>".len());
    let part = xml.get(edges[start / step]..edges[end / step])?;
    Some(format!("<mrow>{part}</mrow>"))
}

// A wrapped paragraph is cut at byte offsets supplied by the native
// renderer. Never split an object, a reference or a UTF-8 sequence, or
// skip anything but whitespace discarded at a line break.
fn wrapped<'a>(parts: &[Span<'a>], lines: &[SlideLine]) -> Option<Vec<Vec<Piece<'a>>>> {
    if lines.is_empty()
        || lines.iter().any(|l| l.start >= l.end)
        || lines.windows(2).any(|l| l[0].end > l[1].start)
    {
        return None;
    }
    let mut rows: Vec<Vec<Piece>> = (0..lines.len()).map(|_| Vec::new()).collect();
    let (mut cursor, mut i) = (0usize, 0usize);
    // Inline style boundaries have no width and consume no bytes in the
    // measured paragraph. Each positioned piece owns a balanced argument,
    // even if a UTF-8 run crosses a row or a makebox boundary.
    let mut rules = Vec::new();
    for part in parts {
        if part.kind == "line-break" {
            // print::newline measures a single LF. Its vertical movement
            // is already in the row origins. Consume the byte only if it
            // falls between two measured lines, never inside a text run.
            let next = lines.partition_point(|line| line.end <= cursor);
            if next == 0 || lines.get(next)?.start <= cursor {
                return None;
            }
            cursor += 1;
            continue;
        }
        if part.kind == "inline-rule" {
            if part.name == "end" {
                rules.pop()?;
            } else {
                rules.push(super::super::text_rule(part.name)?);
            }
            continue;
        }
        let end = cursor.checked_add(length(part, &lines[0], cursor)?)?;
        // A line of a linked caption is still an ordinary text slice.
        // Keep the complete destination on every slice. Counters, tags and
        // other generated captions are atomic and cannot be cut this way.
        let plain = part.kind == "text"
            && matches!(
                part.family,
                "" | "literal"
                    | "typewriter"
                    | "web-url"
                    | "text-link"
                    | "tex-italic"
                    | "tex-emph"
                    | "tex-strong"
                    | "tex-sans"
            );
        let mut at = cursor;
        while at < end {
            if i < lines.len() && lines[i].end <= at {
                i += 1;
                continue;
            }
            let first = lines.get(i).map_or(end, |l| l.start.min(end));
            if at < first {
                if !plain
                    || !part
                        .text
                        .get(at - cursor..first - cursor)?
                        .trim()
                        .is_empty()
                {
                    return None;
                }
                at = first;
                continue;
            }
            let line = lines.get(i)?;
            let mut b = end.min(line.end);
            let section = if plain {
                let j = line.anchors.partition_point(|p| p.0 <= at);
                if let Some(&(next, _)) = line.anchors.get(j) {
                    b = b.min(next);
                }
                let literal = part.text.get(at - cursor..b - cursor)?;
                // A leading source space next to a formula is accounted
                // for by the measured origin of the word that follows it.
                if literal.trim().is_empty() && b < line.end && anchor(line, b).is_some() {
                    at = b;
                    continue;
                }
                piece(part, literal)
            } else if at == cursor && b == end {
                part.clone()
            } else if part.kind == "inline" {
                let xml = inline_piece(&part.text, end - cursor, at - cursor, b - cursor)?;
                piece(part, &xml)
            } else {
                return None;
            };
            rows[i].push(Piece {
                split_address: part.family == "web-url"
                    && part.text == part.name
                    && part.text != section.text,
                part: section,
                origin: anchor(line, at),
                rules: rules.clone(),
            });
            at = b;
        }
        cursor = end;
    }
    if !rules.is_empty() || lines.last()?.end > cursor || rows.iter().any(Vec::is_empty) {
        return None;
    }
    Some(rows)
}
// A single textblock often encloses a title, several paragraphs and a
// display. Each has separate measured rows. Falling back to the top of the
// rectangle for the whole panel can cover the frame title. Commit the
// rendered rows and their citations only if the entire panel was accepted.
// A column layout must be emitted as a unit. When the physical origins
// are unavailable, leave all the markers intact for the tcolorbox writer.
pub(super) fn framed(
    paper: &mut Paper,
    spans: &[Span],
    out: &mut String,
    overlay: &mut Overlay,
) -> Result<bool, String> {
    let mut depth = 0usize;
    let mut boxed_line = false;
    let mut parts = Vec::with_capacity(spans.len());
    for s in spans {
        if s.kind == "statement-end"
            && s.family == "layout"
            && let Some(spec) = s.name.strip_prefix("callout ")
        {
            if spec.starts_with("begin ") {
                depth += 1;
            } else if spec == "end" {
                depth = depth.checked_sub(1).ok_or("unmatched callout end")?;
            } else if spec != "body" {
                return Ok(false);
            }
            continue;
        }
        if s.slide_tag().is_some() {
            if s.lines.is_empty() {
                return Ok(false);
            }
            if depth != 0 && s.lines.iter().any(|l| !l.rules.is_empty()) {
                boxed_line = true;
            }
        }
        parts.push(s.clone());
    }
    if depth != 0 || !boxed_line {
        return Ok(false);
    }
    write_blocks(paper, &parts, None, out, overlay)
}

pub(super) fn panel(
    paper: &mut Paper,
    spans: &[Span],
    rect: Rect,
    out: &mut String,
    overlay: &mut Overlay,
) -> Result<bool, String> {
    let blocks = || spans.chunk_by(|_, next| next.slide_tag().is_none());
    if blocks().nth(1).is_none() {
        return write(paper, spans, Some(rect), out, overlay);
    }
    if blocks().any(|block| block[0].lines.is_empty()) {
        return Ok(false);
    }
    write_blocks(paper, spans, Some(rect), out, overlay)
}

fn write_blocks(
    paper: &mut Paper,
    mut spans: &[Span],
    panel: Option<Rect>,
    out: &mut String,
    overlay: &mut Overlay,
) -> Result<bool, String> {
    let saved = paper.index.clone();
    let checkpoint = out.len();
    let count = overlay.displays.len();
    while !spans.is_empty() {
        if let Some(n) = write_table(paper, spans, out)? {
            spans = &spans[n..];
        } else {
            let n = spans[1..]
                .iter()
                .position(|s| s.slide_tag().is_some())
                .map_or(spans.len(), |i| i + 1);
            if !write(paper, &spans[..n], panel, out, overlay)? {
                out.truncate(checkpoint);
                overlay.displays.truncate(count);
                paper.index = saved;
                return Ok(false);
            }
            spans = &spans[n..];
        }
    }
    Ok(true)
}

// A tabular draws its own rules, but still needs the Beamer block and
// any outer callout borders behind it. Plain rows keep the entire list.
fn backdrop(out: &mut String, line: &SlideLine, skip_grid: usize) {
    let count = line.rules.len().saturating_sub(skip_grid);
    for layer in line
        .layer
        .into_iter()
        .chain(line.rules.iter().take(count).copied())
    {
        let (x, y, w, h) = (layer.x, layer.y, layer.width, layer.height);
        let [top, bottom] = layer.radii;
        for (y, h, [r, g, b]) in layer.bands() {
            writeln!(
                out,
                r"\yuBand{{{x:.3}}}{{{y:.4}}}{{{w:.3}}}{{{h:.4}}}{{{r},{g},{b}}}"
            )
            .unwrap();
        }
        let [r, g, b] = layer.ink;
        if top > 0. || bottom > 0. {
            writeln!(out,r"\yuPanelFill{{{x:.3}}}{{{y:.3}}}{{{w:.3}}}{{{h:.3}}}{{{r},{g},{b}}}{{{top:.3}}}{{{bottom:.3}}}").unwrap();
        } else {
            writeln!(
                out,
                r"\yuBand{{{x:.3}}}{{{y:.3}}}{{{w:.3}}}{{{h:.3}}}{{{r},{g},{b}}}"
            )
            .unwrap();
        }
    }
}

fn group_display(head: &Span, lines: &[SlideLine]) -> bool {
    lines.len() > 1
        || head.text.trim_start().starts_with("<mtable")
        || [
            "<label",
            "<tag",
            "<plain-tag",
            "<numbered",
            "<notag",
            "<intertext",
        ]
        .iter()
        .any(|t| head.text.contains(t))
}

pub(super) fn write(
    paper: &mut Paper,
    spans: &[Span],
    panel: Option<Rect>,
    out: &mut String,
    overlay: &mut Overlay,
) -> Result<bool, String> {
    let Some((head, parts)) = spans.split_first() else {
        return Ok(false);
    };
    let Some(style) = Style::read(head) else {
        return Ok(false);
    };
    if let Some(spec) = head
        .slide_tag()
        .and_then(|s| s.split_once(" label ").map(|v| v.1))
    {
        let width = spec
            .parse::<u32>()
            .ok()
            .filter(|v| (1..=2_000_000).contains(v))
            .ok_or("invalid label width")? as f32
            / 1000.;
        let mut text = String::new();
        for part in parts {
            // A coordinate deck uses Unicode fonts and preserves ideographic
            // spaces and symbols in the same face as the surrounding text.
            if part.kind == "text" && part.family.is_empty() {
                let mut s = String::new();
                let mut chars = part.text.chars().peekable();
                while let Some(c) = chars.next() {
                    if ('₀'..='₉').contains(&c) {
                        s.push_str(r"\textsubscript{");
                        s.push(char::from(b'0' + (u32::from(c) - 0x2080) as u8));
                        while let Some(d) = chars.next_if(|d| ('₀'..='₉').contains(d)) {
                            s.push(char::from(b'0' + (u32::from(d) - 0x2080) as u8));
                        }
                        s.push('}');
                    } else if c.is_ascii() || c == '\u{a0}' {
                        s.push_str(&super::super::escape(&c.to_string())?);
                    } else {
                        s.push(c)
                    }
                }
                if let Some((_, [r, g, b])) = part.slide_style {
                    write!(text, r"{{\color[RGB]{{{r},{g},{b}}}{s}}}").unwrap();
                } else {
                    text.push_str(&s)
                }
            } else if let Some(tex) = super::super::inline(part, &mut paper.index)? {
                text.push_str(&tex);
            } else {
                return Err("expected slide label text".into());
            }
        }
        if style.bold {
            text = format!(r"\textbf{{{text}}}")
        }
        writeln!(
            out,
            r"\SlideText{{{:.3}}}{{{:.3}}}{{{width:.3}}}{{{}}}{{{:.3}}}{{{text}}}",
            style.dx, style.baseline, style.align, style.em
        )
        .unwrap();
        return Ok(true);
    }
    let fallback;
    let mut align = "l";
    let lines = if !head.lines.is_empty() {
        head.lines
    } else if let Some(r) = panel.filter(|r| {
        !style.flow
            && style.baseline > 0.
            && style.baseline >= r.y as f32
            && style.baseline <= (r.y + r.height) as f32
    }) {
        align = style.align;
        fallback = [SlideLine {
            x: r.x as f32 + style.dx,
            baseline: style.baseline,
            width: r.width as f32,
            marker_raise: 1.25,
            ..SlideLine::default()
        }];
        &fallback
    } else {
        return Ok(false);
    };
    if lines.iter().any(|p| {
        ![p.x, p.baseline, p.width]
            .into_iter()
            .all(|v| v.is_finite() && v.abs() < 15_000.)
    }) {
        return Ok(false);
    }
    let display = head.kind == "display";
    let drawing = head.kind == "drawing";
    let graphic = head.kind == "graphic";
    if display || drawing || graphic {
        if !parts.is_empty() {
            return Ok(false);
        }
    } else if parts.is_empty()
        || parts.iter().any(|p| {
            !(p.kind == "line-break" && p.text.is_empty())
                && !matches!(
                    p.kind,
                    "text"
                        | "inline-rule"
                        | "glue"
                        | "inline"
                        | "ref"
                        | "auto-ref"
                        | "prefix-ref"
                        | "page"
                        | "citation"
                        | "caption"
                )
        })
    {
        return Ok(false);
    }
    // Keep the AMS environment in charge of alignment, tags and references.
    let group = display && group_display(head, lines);
    if group && lines[0].display.is_none() {
        return Ok(false);
    }
    let rows = if group {
        vec![vec![]]
    } else if let Some(rows) = wrapped(parts, lines) {
        rows
    } else if lines.len() == 1
        && !parts
            .iter()
            .any(|p| matches!(p.kind, "inline-rule" | "line-break"))
    {
        vec![
            parts
                .iter()
                .map(|part| Piece {
                    part: part.clone(),
                    split_address: false,
                    origin: None,
                    rules: Vec::new(),
                })
                .collect(),
        ]
    } else {
        return Ok(false);
    };
    for (row, line) in rows.iter().zip(lines) {
        backdrop(out, line, 0);
        if graphic {
            let image = super::super::super::scene::graphic::Graphic::parse(&head.text)?;
            let w = line.width.max(0.01);
            writeln!(
                out,
                r"\yuAt{{{:.3}}}{{{:.3}}}{{{w:.3}}}{{l}}{{10}}{{\includegraphics[width={w:.3}bp]{{{}}}}}",
                line.x, line.baseline + line.depth, image.name
            ).unwrap();
            continue;
        }
        if drawing {
            // A drawing inside a table owns one physical cell, and its
            // reference point is the bottom of the measured rectangle.
            let graphics = super::panels::render_with_unit("drawing", &head.text, Some(10))?;
            let w = line.width.max(0.01);
            writeln!(
                out,
                r"\yuAt{{{:.3}}}{{{:.3}}}{{{w:.3}}}{{l}}{{10}}{{\resizebox{{{w:.3}bp}}{{!}}{{{graphics}}}}}",
                line.x, line.baseline + line.depth
            ).unwrap();
            continue;
        }
        if group && let Some([left, top, width]) = line.display {
            let tex = super::super::display::render(&head.text, &mut paper.index)?;
            let start = out.len();
            let tex = if overlay.step != 0 {
                format!("\\uncover<{}->{{%\n{tex}}}%", overlay.step + 1)
            } else {
                tex
            };
            let [r, g, b] = head.slide_style.map_or([0; 3], |v| v.1);
            let size = style.text_size(head);
            let face = style.face;
            let lead = 1.2 * size;
            // After the empty first line TeX uses either baselineskip
            // or a 1pt lineskip above a tall first row. amsmath cancels
            // the initial jot, leaving the remaining rows untouched.
            let first = line.baseline - lead * (72. / 72.27);
            let top = if top < first - 0.01 {
                top - 72. / 72.27
            } else {
                first
            };
            writeln!(
                out,
                r"\begin{{textblock*}}{{{width:.3}bp}}({left:.3}bp,{top:.3}bp)
\linewidth=\hsize\columnwidth=\hsize
{face}\fontsize{{{size:.3}pt}}{{{lead:.3}pt}}\selectfont\color[RGB]{{{r},{g},{b}}}
\abovedisplayskip=0pt\abovedisplayshortskip=0pt
\belowdisplayskip=0pt\belowdisplayshortskip=0pt
{tex}
\end{{textblock*}}"
            )
            .unwrap();
            if overlay.step != 0 {
                overlay.displays.push(start..out.len());
            }
            continue;
        }
        let mut body = String::new();
        if display {
            let expr = math::formula(&head.text)?;
            styled(&mut body, &style, head, &format!(r"$\displaystyle {expr}$"));
        }
        // A section link can have separate boxes for Latin and Japanese
        // text on the same line. Link the assembled line once so that the
        // inter-script spaces are clickable as well.
        let linked_row = row.first().map(|p| p.part.name).filter(|name| {
            row.len() > 1
                && row.iter().all(|p| {
                    p.part.family == "text-link"
                        && p.part.name == *name
                        && matches!(p.part.kind, "text" | "inline")
                })
        });
        let (mut from, mut offset) = (0, 0.);
        for (
            i,
            Piece {
                part,
                split_address,
                origin,
                rules,
            },
        ) in row.iter().enumerate()
        {
            // Bound the advance, leaving the formula or prose itself intact.
            // In particular XeCJK cannot infer the gap across a color group.
            if let Some(left) = origin.filter(|&x| x > offset)
                && part.kind != "glue"
                && i != 0
            {
                let text = body.split_off(from);
                let width = left - offset;
                write!(body, r"\makebox[{width:.3}bp][l]{{{text}}}").unwrap();
                from = body.len();
                offset = left;
            }
            let unlinked;
            let part = if linked_row.is_some() {
                unlinked = super::super::Span {
                    family: "",
                    name: "",
                    ..part.clone()
                };
                &unlinked
            } else {
                part
            };
            let Some(mut tex) = inline_fragment(part, &mut paper.index, *split_address)? else {
                return Err("missing slide inline".into());
            };
            if part.kind == "text" && part.family.is_empty() && part.text.contains('　') {
                let quad = if style.face == r"\yuIpa" {
                    r"\hspace{1em}"
                } else {
                    r"\hspace{.962216em}"
                };
                tex = part
                    .text
                    .split('　')
                    .map(super::super::escape)
                    .collect::<Result<Vec<_>, _>>()?
                    .join(quad);
            }
            if !rules.is_empty() && !tex.is_empty() {
                tex = format!("{}{}{}", rules.concat(), tex, "}".repeat(rules.len()));
            }
            if part.kind == "glue" && !part.text.starts_with("rule ") {
                body.push_str(&tex);
            } else if part.kind == "text" && part.text.trim() == "•" && i == 0 {
                styled(&mut body, &style, part, r"$\bullet$");
            } else if part.kind == "text" && part.text.trim() == "▶" && i == 0 {
                let mut marker = part.clone();
                if head.stock.is_some() {
                    marker.slide_style = Some((0, [51, 51, 179]));
                }
                styled(
                    &mut body,
                    &style,
                    &marker,
                    &format!(
                        r"\raisebox{{{}pt}}{{$\blacktriangleright$}}",
                        line.marker_raise
                    ),
                );
            } else {
                // Paragraph separators are control characters of the print
                // job; a literal space between two runs remains significant.
                styled(&mut body, &style, part, tex.trim_matches(['\n', '\r']));
            }
        }
        if !body.is_empty() {
            if let Some(key) = linked_row {
                body = format!(r"\hyperref[{}]{{{body}}}", paper.index.label_key(key));
            }
            let w = line.width.max(0.01);
            let n = style.text_size(head);
            writeln!(
                out,
                r"\yuAt{{{:.3}}}{{{:.3}}}{{{w:.3}}}{{{align}}}{{{n:.3}}}{{{body}}}",
                line.x, line.baseline
            )
            .unwrap();
        }
    }
    Ok(true)
}
