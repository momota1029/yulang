//! One editable Beamer environment for all continuations. Do not replay
//! page-specific coordinates or turn a display into an unbreakable panel.
use super::{Layout, Paper, Span, block, split, take_text};
use std::fmt::Write;

pub(in super::super) fn size_command(size: u16, base: u16) -> String {
    // Invert the class size table. For example, 17pt is \Large at
    // 12pt but \LARGE at 11pt.
    let steps = match base {
        8 => [5, 5, 6, 7, 8, 10, 11, 12, 14, 17],
        9 => [5, 6, 7, 8, 9, 10, 11, 12, 14, 17],
        10 => [5, 7, 8, 9, 10, 12, 14, 17, 21, 25],
        12 => [6, 8, 10, 11, 12, 14, 17, 21, 25, 25],
        _ => [6, 8, 9, 10, 11, 12, 14, 17, 21, 25],
    };
    let names = [
        "tiny",
        "scriptsize",
        "footnotesize",
        "small",
        "normalsize",
        "large",
        "Large",
        "LARGE",
        "huge",
        "Huge",
    ];
    if let Some(i) = steps.iter().position(|&n| n == size) {
        return format!("\\{}", names[i]);
    }
    format!(
        r"\fontsize{{{size}pt}}{{{:.1}pt}}\selectfont",
        size as f32 * 1.2
    )
}

// A ratio uses TeX's fixed-point precision. Emit the shortest decimal
// that rounds back to the same number of scaled points.
fn column_width(p: &Span) -> Result<String, String> {
    let n = p
        .text
        .parse::<u32>()
        .ok()
        .filter(|&n| n > 0)
        .ok_or("invalid column width")?;
    if p.kind == "column-width" && n <= 2_000_000 {
        return Ok(format!("{}bp", f64::from(n) / 1000.));
    }
    if p.kind == "column-ratio" && n <= 2 * 65536 {
        let width = f64::from(n) / 65536.;
        for digits in 0..=5 {
            let scale = 10f64.powi(digits);
            let short = (width * scale).round() / scale;
            if (short * 65536.).round() == f64::from(n) {
                return Ok(format!("{short}\\textwidth"));
            }
        }
    }
    Err("column outside Beamer sheet".into())
}

struct Columns {
    before: u16,
    active: bool,
}

#[derive(Default)]
struct List {
    env: &'static str,
    // Itemize does not increment the LaTeX enumerate depth.
    counter: Option<i32>,
}

fn list_marker(p: &Span, lists: &mut [List], body: &mut String) -> Result<String, String> {
    let (list, outer) = lists.split_last_mut().ok_or("item outside a frame list")?;
    if p.family != "explicit" {
        if let Some(number) = &mut list.counter {
            let next = number.checked_add(1).ok_or("invalid enumeration counter")?;
            let stated = p.text.strip_suffix('.').unwrap_or(&p.text);
            let value = if stated.is_empty() {
                next
            } else {
                stated
                    .parse::<i32>()
                    .ok()
                    .filter(|&n| n > 0)
                    .ok_or("invalid enumeration label")?
            };
            if next != value {
                let depth = outer.iter().filter(|l| l.counter.is_some()).count();
                let name = ["enumi", "enumii", "enumiii", "enumiv"]
                    .get(depth)
                    .ok_or("enumeration too deep")?;
                writeln!(body, "\\setcounter{{{name}}}{{{}}}", value - 1).unwrap();
            }
            *number = value;
        }
        return Ok(r"\item".into());
    }
    let text = super::super::escape(&p.text)?;
    Ok(if text.contains(']') {
        format!("\\item[{{{text}}}]")
    } else {
        format!("\\item[{text}]")
    })
}

fn display_line(paper: &mut Paper, line: &[Span]) -> Result<(), String> {
    let mut parts = if line.first().is_some_and(|s| s.kind == "paragraph") {
        &line[1..]
    } else {
        line
    };
    let mut tex = String::new();
    while let Some((p, rest)) = parts.split_first() {
        match p.kind {
            "inline" => tex.push_str(&super::super::math::formula(&p.text)?),
            "glue" if p.text.starts_with("2000 ") => tex.push_str("\\qquad "),
            "glue" if p.text.starts_with("1000 ") => tex.push_str("\\quad "),
            _ => {
                let n = parts
                    .iter()
                    .position(|v| matches!(v.kind, "inline" | "glue"))
                    .unwrap_or(parts.len())
                    .max(1);
                let mut note = &parts[..n];
                let text = take_text(&mut note, &mut paper.index)?;
                if !note.is_empty() {
                    return Err("expected a formula or note in displayline".into());
                }
                write!(tex, "\\text{{{text}}}").unwrap();
                parts = &parts[n..];
                continue;
            }
        }
        parts = rest;
    }
    writeln!(
        paper.body,
        "\\begin{{equation*}}\n{tex}\n\\end{{equation*}}"
    )
    .unwrap();
    Ok(())
}

// Paragraph size sets the baseline skip. An inline declaration, such
// as a smaller source after \hfill, must end before the paragraph does.
// Keep adjacent text, references and math in the same TeX group.
pub(in super::super) fn paragraph_text(
    spans: &mut &[Span],
    index: &mut super::super::Index,
    current: u16,
    base: u16,
) -> super::Tex {
    let mut out = String::new();
    let mut active = current;
    while let Some((first, mut tail)) = spans.split_first() {
        // Explicit point sizes already carry a local fontsize declaration.
        let size = match first.slide_style.filter(|_| first.points.is_none()) {
            Some((n @ 1..=72, _)) => n as u16,
            Some((0, _)) | None => current,
            _ => return Err("invalid inline Beamer text size".into()),
        };
        let Some(part) = super::super::inline_run(first, &mut tail, index, Some((size, base)))?
        else {
            break;
        };
        if active != size {
            if active != current {
                out.push('}');
            }
            if size != current {
                out.push('{');
                out.push_str(&size_command(size, base));
                out.push_str(if part.starts_with(char::is_whitespace) {
                    "{}"
                } else {
                    " "
                });
            }
            active = size;
        }
        super::super::push_inline(&mut out, first, tail, &part, index);
        *spans = tail;
    }
    if active != current {
        out.push('}');
    }
    Ok(out)
}

pub(super) fn write(
    paper: &mut Paper,
    layout: Layout,
    marker: &Span,
    title: &str,
    mut body: &[Span],
) -> Result<(), String> {
    if body.iter().any(|p| p.kind == "slide-pause") {
        if marker.kind == "slide-flow" {
            return Err("pause and frame breaks cannot share a slide".into());
        }
        if body.split(|p| p.kind == "slide-pause").any(|step| {
            step.iter().all(|p| match p.kind {
                "text" => p.text.trim().is_empty(),
                "paragraph" | "list-start" | "list-spacing" | "list-end" | "slide-label"
                | "new-par" | "skip" | "stretch" => true,
                _ => false,
            })
        }) {
            return Err("pause requires content between slide steps".into());
        }
    }
    let mut options = String::new();
    if marker.kind == "slide-flow" {
        let fraction = marker
            .text
            .parse::<f64>()
            .ok()
            .filter(|v| (0.0001..=1.).contains(v))
            .ok_or("invalid Beamer frame fraction")?;
        options.push_str("allowframebreaks");
        if fraction != 0.95 {
            write!(options, "={fraction}").unwrap();
        }
        options.push(',');
    }
    options.push_str(match marker.family {
        "top" => "t",
        "bottom" => "b",
        "stretch" => "s",
        "" | "center" => "c",
        _ => return Err("invalid Beamer frame alignment".into()),
    });
    if marker.name == "plain" {
        options.push_str(",plain");
    }
    let argument = if title.is_empty() {
        String::new()
    } else {
        format!("{{{title}}}")
    };
    let options = if layout.stock_frames() && options == "c" {
        String::new()
    } else {
        format!("[{options}]")
    };
    writeln!(paper.body, "\\begin{{frame}}{options}{argument}").unwrap();
    let frame_start = paper.body.len();
    let base = layout.body_size();
    let mut current = base;
    let mut lists = Vec::new();
    let mut blocks = Vec::new();
    let mut resume_paragraph = false;
    let mut item: Option<String> = None;
    let mut columns: Option<Columns> = None;
    let mut side = "l";
    while let Some((p, tail)) = body.split_first() {
        if !paper.body.ends_with('\n') {
            paper.body.push('\n');
        }
        if let Some(n) = p.slide_size.filter(|&n| n != current) {
            if !(1..=72).contains(&n) {
                return Err("invalid Beamer text size".into());
            }
            writeln!(paper.body, "{}", size_command(n, base)).unwrap();
            current = n;
        }
        let mut item_text = false;
        if let Some(label) = item.take() {
            paper.body.push_str(&label);
            if matches!(
                p.kind,
                "paragraph"
                    | "display"
                    | "list-start"
                    | "list-end"
                    | "list-label"
                    | "slide-break"
                    | "bullet"
                    | "column-group"
            ) {
                paper.body.push('\n');
            } else {
                paper.body.push(' ');
                item_text = true;
            }
        }
        match p.kind {
            "cover-start" => {
                let (fields, rest) = split(tail, "cover-end")?;
                super::cover::declare(paper, fields)?;
                paper.body.push_str("\\titlepage\n");
                body = rest;
                continue;
            }
            "section-page" => paper
                .body
                .push_str("\\centering\\Large\\insertsectionhead\n"),
            "statement-end" if p.family == "layout" && p.name.starts_with("tabular ") => {
                use super::super::imported_table::{Placement, render};
                let spec = &p.name["tabular ".len()..];
                let line = layout.width();
                let measured = format!("measured {line} {} {spec}", 72. / 72.27);
                let mut rest = tail;
                let tex = render(
                    &measured,
                    &mut rest,
                    &mut paper.index,
                    (f32::from(current), f32::from(current) * 1.2),
                    None,
                    Placement::Slide {
                        base,
                        current,
                        plain: layout.frames.plain_tables,
                        centered: side == "table",
                    },
                )?;
                writeln!(paper.body, "{}", tex.trim()).unwrap();
                body = rest;
                continue;
            }
            "column-group" => {
                if columns.is_some() {
                    return Err("nested column groups".into());
                }
                if !matches!(p.family, "t" | "T" | "c" | "b") {
                    return Err("invalid column alignment".into());
                }
                let opt = match p.text.as_str() {
                    "text" => ",onlytextwidth",
                    "paper" => "",
                    _ => return Err("invalid column scope".into()),
                };
                writeln!(paper.body, "\\begin{{columns}}[{}{opt}]", p.family).unwrap();
                columns = Some(Columns {
                    before: current,
                    active: false,
                });
            }
            "column-ratio" | "column-width" => {
                let state = columns.as_mut().ok_or("column outside columns")?;
                // A display can resume its paragraph only in its own
                // minipage. The next column consumes its opener below.
                resume_paragraph = false;
                if state.active {
                    paper.body.push_str("\\end{column}\n");
                }
                current = state.before;
                side = "l";
                state.active = true;
                writeln!(paper.body, "\\begin{{column}}{{{}}}", column_width(p)?).unwrap();
                // A column starts in horizontal mode (\leavevmode). Its
                // first paragraph marker opens the text, an empty line
                // here would insert an extra row above a top-aligned item.
                if let [first, rest @ ..] = tail
                    && first.kind == "paragraph"
                {
                    body = rest;
                    continue;
                }
            }
            "columns-end" => {
                // The first prose span after columns has a paragraph
                // marker even without a blank line in the source. Only
                // suppress that opener. Keep explicit new-par and skips.
                resume_paragraph = tail.first().is_some_and(|s| s.kind == "paragraph");
                let state = columns
                    .take()
                    .filter(|v| v.active)
                    .ok_or("end outside column")?;
                current = state.before;
                side = "l";
                paper.body.push_str("\\end{column}\n\\end{columns}\n");
            }
            "references-start" => {
                let (entries, rest) = split(tail, "references-end")?;
                if let Some(n) = entries
                    .iter()
                    .find_map(|s| s.slide_size)
                    .filter(|&n| n != current)
                {
                    writeln!(paper.body, "{}", size_command(n, base)).unwrap();
                    current = n;
                }
                let text = block(paper, &body[..entries.len() + 2])?;
                writeln!(paper.body, "{}", text.trim()).unwrap();
                body = rest;
                continue;
            }
            "slide-label" => super::frame_label(paper, &p.text)?,
            "subtitle-start" => {
                let (mut text, rest) = split(tail, "subtitle-end")?;
                let sub = take_text(&mut text, &mut paper.index)?;
                if !text.is_empty() {
                    return Err("invalid slide subtitle".into());
                }
                writeln!(paper.body, "\\framesubtitle{{{sub}}}").unwrap();
                body = rest;
                continue;
            }
            "notes-start" => {
                let (lines, rest) = split(tail, "notes-end")?;
                let note = block(paper, lines)?;
                writeln!(paper.body, "\\note{{{}}}", note.trim()).unwrap();
                body = rest;
                continue;
            }
            "slide-pause" => paper.body.push_str("\\pause\n"),
            "slide-break" => paper.body.push_str("\\framebreak\n"),
            "new-par" => paper.body.push('\n'),
            "stretch" => paper.body.push_str("\\vfill\n"),
            "skip" if matches!(p.name, "smallskip" | "medskip" | "bigskip") => {
                writeln!(paper.body, "\\{}", p.name).unwrap()
            }
            "skip" => {
                let bp = p
                    .text
                    .parse::<i32>()
                    .ok()
                    .or_else(|| i32::try_from(p.level).ok())
                    .filter(|n| n.unsigned_abs() <= 64000)
                    .ok_or("invalid vertical skip")?;
                writeln!(paper.body, "\\vspace{{{}bp}}", f64::from(bp) / 1000.).unwrap();
            }
            "justification" if p.text == "d" => {
                let (line, rest) = split(tail, "justification")?;
                display_line(paper, line)?;
                resume_paragraph = true;
                body = rest;
                continue;
            }
            "justification" if p.family == "block" => {
                let name = p.name;
                if !matches!(name, "block" | "alertblock" | "exampleblock") {
                    return Err("unknown Beamer block".into());
                }
                match p.text.as_str() {
                    "h" | "p" => {
                        let mut rest = tail;
                        let mut title = String::new();
                        if p.text == "h" {
                            let (mut text, next) = split(tail, "justification")?;
                            if text.first().is_some_and(|s| s.kind == "paragraph") {
                                text = &text[1..];
                            }
                            title = take_text(&mut text, &mut paper.index)?;
                            if !text.is_empty() {
                                return Err("invalid block title".into());
                            }
                            rest = next;
                        }
                        blocks.push((name, current));
                        writeln!(paper.body, "\\begin{{{name}}}{{{title}}}").unwrap();
                        body = rest;
                        continue;
                    }
                    "l" => {
                        let (_, size) = blocks
                            .pop()
                            .filter(|v| v.0 == name)
                            .ok_or("unmatched end of block")?;
                        current = size;
                        writeln!(paper.body, "\\end{{{name}}}").unwrap();
                    }
                    _ => return Err("invalid block marker".into()),
                }
            }
            "justification"
                if p.text == "c"
                    && tail.first().is_some_and(|s| s.name.starts_with("tabular ")) =>
            {
                side = "table";
            }
            "justification" => {
                if side == "table" {
                    side = "l";
                }
                let (next, cmd) = match p.text.as_str() {
                    "m" | "c" => ("c", "\\centering\n"),
                    "r" | "e" => ("r", "\\raggedleft\n"),
                    _ => ("l", "\\raggedright\n"),
                };
                if side != next {
                    if side != "l" {
                        paper.body.push_str("\\par\n");
                    }
                    paper.body.push_str(cmd);
                    side = next;
                }
            }
            "list-start" => {
                let numbered = p.text == "numbers"
                    || p.text.is_empty()
                        && tail
                            .iter()
                            .take_while(|s| s.kind != "list-end")
                            .find(|s| s.kind == "list-label")
                            .is_some_and(|s| s.text.ends_with('.'));
                let env = if numbered {
                    "enumerate"
                } else if p.text == "description" {
                    "description"
                } else {
                    "itemize"
                };
                lists.push(List {
                    env,
                    counter: numbered.then_some(0),
                });
                writeln!(paper.body, "\\begin{{{env}}}").unwrap();
            }
            "list-end" => {
                let list = lists.pop().ok_or("end outside a frame list")?;
                writeln!(paper.body, "\\end{{{}}}", list.env).unwrap();
            }
            "list-spacing" if matches!(p.family, "itemsep" | "itemsep-mm") => {
                let unit = if p.family == "itemsep-mm" { "mm" } else { "ex" };
                let n = p
                    .name
                    .parse::<u16>()
                    .ok()
                    .filter(|&n| n <= 12000)
                    .ok_or("invalid item separation")?;
                writeln!(
                    paper.body,
                    "\\setlength{{\\itemsep}}{{{}{unit}}}",
                    f64::from(n) / 1000.
                )
                .unwrap();
            }
            "list-spacing" | "paragraph-skip" => {}
            "list-label" | "bullet" => {
                item = Some(list_marker(p, &mut lists, &mut paper.body)?);
            }
            "paragraph" => {
                if !(layout.stock_frames() && paper.body.len() == frame_start)
                    && !resume_paragraph
                    && !tail
                        .first()
                        .is_some_and(|s| matches!(s.kind, "list-label" | "bullet"))
                    && !paper.body.ends_with("\n\n")
                {
                    paper.body.push('\n');
                }
                resume_paragraph = false;
            }
            "drawing" | "sketch" => {
                // The slide font is in TeX points. Use the same physical
                // unit as the PDF painter, without the list glue introduced
                // by a center environment in a top-aligned column.
                let unit = f64::from(current) * 72. / 72.27;
                let picture = super::panels::render_article(p.kind, &p.text, unit)?;
                writeln!(paper.body, "{picture}").unwrap();
            }
            "display" => {
                let text = super::super::display::render_as(&p.text, &mut paper.index, true)?;
                writeln!(paper.body, "{}", text.trim()).unwrap();
                resume_paragraph = true;
            }
            _ => {
                let mut rest = body;
                let mut text = paragraph_text(&mut rest, &mut paper.index, current, base)?;
                let consumed = rest.len() != body.len();
                if !consumed {
                    text = block(paper, &body[..1])?;
                }
                // A rendered reference can start with '[' even if its
                // source span does not. Protect it from \item's option.
                let text = text.trim();
                if item_text && text.starts_with('[') {
                    paper.body.push_str("{}");
                }
                writeln!(paper.body, "{text}").unwrap();
                if consumed {
                    body = rest;
                    continue;
                }
            }
        }
        body = tail;
    }
    if !blocks.is_empty() {
        return Err("unclosed frame block".into());
    }
    if columns.is_some() {
        return Err("unclosed frame columns".into());
    }
    if !lists.is_empty() {
        return Err("unclosed frame list".into());
    }
    paper.body.push_str("\\end{frame}\n");
    Ok(())
}
