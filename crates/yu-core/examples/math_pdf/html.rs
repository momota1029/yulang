//! Emit the HTML structure and validate the MathML before laying out
//! the collected cells. The author's manuscript executes just once.
mod drawing;
mod inputs;
mod list;
pub(super) mod reader;
mod selection;
mod spacing;
mod svg;
use super::scene::{language, references::Index};
use std::fmt::Write;
use yu_core::typeset::html::inputs::Controls;

// The binary operator uses the same text face as named operators even
// when there is no mtext or prefix operator elsewhere on the page.
const BINARY_MODULUS: &str = "mo lspace='0.277778em' rspace='0.277778em'";

const HEADER: &str = r#"<!doctype html>
<html lang="ja"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Yumark</title>
<style>
body{margin:3rem auto;padding:0 1rem;max-width:36em;line-height:1.95;color:#182737;font-family:serif}
p:has(>.fill){display:flow-root}
p,h1,h2,h3,h4,h5,h6{white-space:pre-wrap;overflow-wrap:anywhere;margin:0 0 .7em}
h1,h2,h3,h4,h5,h6{font-size:inherit;break-after:avoid;break-inside:avoid}
ul,ol{margin:0 0 .7em;padding:0;display:grid;grid-template-columns:max-content minmax(0,1fr);column-gap:.5em}
li{grid-column:1/-1;display:grid;grid-template-columns:subgrid}
li::before{content:attr(data-marker);text-align:end;min-width:1em}
li>p{grid-column:2;margin:0;text-indent:0!important}
li>:is(ul,ol){grid-column:2;margin:0}
table,svg{margin:1em auto}td{padding:0 1em}svg{display:block;max-width:100%}
a{color:#006b68;text-underline-offset:.22em}
a:hover,:target{background:#fff0b6}
math{font-family:'Latin Modern Math',math}
p math[display=inline]{margin-inline:0}
/* A collapsible, zero-font space inherits the measured word spacing.
   The browser discards it at either edge of a wrapped line. */
[data-math-gap]{word-spacing:.25em;line-height:0}
[data-math-gap]::before{content:' ';white-space:normal;font-size:0;word-spacing:inherit}
.yu-keep{white-space:nowrap}
/* A formula starts a new inline formatting context. Only the paragraph
   takes a first-line indent, never the SVG or its selection overlay. */
[data-formula]{display:inline-block;position:relative;line-height:0;white-space:nowrap;text-indent:0}
[data-formula]>svg{display:inline;margin:0;overflow:visible;max-width:none;pointer-events:none;-webkit-user-select:none;user-select:none}
/* Even an empty MathML box can contribute a minimum width in Firefox. */
[data-formula]>math{position:absolute;left:0;top:0;display:inline-block;width:0;height:0;overflow:hidden;clip:rect(0,0,0,0);clip-path:inset(50%);white-space:nowrap;pointer-events:none;-webkit-user-select:none;user-select:none}
[data-formula]>math *{display:inline}
/* Compress only the selection text to minimize fallback font differences.
   Leave the caret up to 46% of a cell (4.2px) at the start and 1.5px
   at the end for drags along the rounded edges of the responsive SVG.
   The two negative margins cancel the line height without removing
   the text from inline selection in Chromium. WebKit drops text from
   a clipped zero-height box, so keep 1px and offset it in the margin. */
.yu-text{display:inline-block;position:relative;width:100%;margin-inline-end:-100%;height:1px;margin-bottom:-1px;vertical-align:baseline;container-type:inline-size;white-space:pre;line-height:0;word-spacing:0;text-align:left;direction:ltr;text-indent:0;color:transparent;-webkit-user-select:text;user-select:text;cursor:text;forced-color-adjust:none;overflow-x:clip;overflow-y:visible;overflow-clip-margin:1px}
.yu-text>span{--yu-start:min(420px,4600cqi / var(--n));display:inline-block;position:relative;top:var(--dy,0em);margin-top:-.89em;margin-bottom:-.26em;width:calc(10000% + 150px);height:1.15em;font:1em/1.15 monospace;text-indent:var(--yu-start);letter-spacing:calc((10000cqi - var(--yu-start)) / var(--n) - 1ch);transform-origin:0 50%;transform:scale(.01,var(--sy,1));-webkit-user-select:text;user-select:text}
.yu-text>span::selection{color:transparent;background:rgba(78,146,236,.4)}
@media print{.yu-text{display:none}}
[data-formula].rhs{padding-inline-start:.278em}
/* Prefer a face with horizontal assemblies for long notes. */
math:has(mo.brace,mo[stretchy=true]:first-child){font-family:'STIX Two Math','Asana Math',math}
mo[form=prefix],mo[lspace='0.277778em']{font-family:var(--body,serif);font-style:normal;white-space:pre}
mtext{font-family:var(--body,serif);white-space:pre}
/* A relation's line box can cover the center of its upper label. */
math mtext a{position:relative;z-index:1}
mtable[columnalign=left]>mtr>mtd{text-align:left}
mrow.infer mtd{math-style:normal}
mtable[data-smallmatrix]{math-depth:1;font-size:math;math-style:compact}
mtable[data-smallmatrix]>mtr>mtd{padding:.1em .2em;math-style:compact}
mtable.premises>mtr>mtd{padding-inline:1em}
mtable.premises>mtr>mtd:first-child{padding-inline-start:0}
mtable.premises>mtr>mtd:last-child{padding-inline-end:0}
mrow.infer>mtext{font-variant:small-caps;font-size:smaller;padding-inline-start:.28em}
mtable[columnalign="right left"]>mtr>mtd:first-child{text-align:right;padding-right:0}
mtable[columnalign="right left"]>mtr>mtd:last-child{text-align:left;padding-left:0}
.multline{margin:.8em 0;overflow-x:auto;overflow-y:hidden;padding-block:.45em;break-inside:avoid}
.multline>:is(math,[data-formula]){display:block;width:max-content;margin:.4em auto}
.multline>:is(math,[data-formula]):first-child{margin-left:0}
.multline>div{display:flex;justify-content:safe flex-end;align-items:baseline}
.multline .tag:empty{margin:0}
/* Some math fonts have no horizontal assembly for the bar. Keep the
   MathML operator and span the base with one rule in the current color. */
@supports selector(mover:has(>mo)){
  mover:has(>mo[stretchy=true]:not(.brace):not(.wide):last-child){border-top:.055em solid;padding-top:.12em}
  munder:has(>mo[stretchy=true]:not(.brace):not(.wide):last-child){border-bottom:.055em solid;padding-bottom:.12em}
  :is(mover,munder)>mo[stretchy=true]:not(.brace):not(.wide):last-child{font-size:0}
}
.equations{display:grid;align-items:baseline;grid-template-columns:1fr repeat(var(--pairs,1),max-content max-content) 1fr;row-gap:.8em;overflow-x:auto;overflow-y:hidden;padding-block:.45em;margin:.8em 0}
.equations.derivation{align-items:center}
.equations .intertext{grid-column:1/-1;min-width:0;white-space:pre-wrap;overflow-wrap:anywhere;break-after:avoid}
.equations :is(math,[data-formula]){grid-column:2/-2;justify-self:center}
.equations .lhs{grid-column:2;justify-self:end}
.equations .rhs{grid-column:3;justify-self:start}
.steps{display:grid;grid-column:2/4;grid-template-columns:repeat(var(--pairs,1),max-content max-content);align-items:baseline;row-gap:.4em}
.steps .lhs{grid-column:1}
.steps .rhs{grid-column:2}
.steps :is(math,[data-formula]):not([class]){grid-column:1/-1;justify-self:center}
.tag{grid-column:-2;justify-self:end;margin-left:1em}
</style>
<body>
"#;

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn render(
    layout: &super::Layout,
    source: &str,
    entry: &std::path::Path,
) -> Result<String, String> {
    render_commands(&layout.commands, source, entry, &layout.files)
}

#[cfg(not(target_arch = "wasm32"))]
fn render_commands(
    commands: &str,
    source: &str,
    entry: &std::path::Path,
    files: &[yu_core::effect::nominal::syntax::SourceFile],
) -> Result<String, String> {
    with_images(commands, source, entry, files, None, |cells| {
        Ok(svg::images(cells))
    })
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn publication(
    layout: &super::Layout,
    source: &str,
    entry: &std::path::Path,
) -> Result<yu_core::typeset::html::inputs::Publication, String> {
    let mut controls = Controls::default();
    let html = with_images(
        &layout.commands,
        source,
        entry,
        &layout.files,
        Some(&mut controls),
        |cells| Ok(svg::images(cells)),
    )?;
    Ok(yu_core::typeset::html::inputs::Publication { html, controls })
}

fn with_images(
    commands: &str,
    source: &str,
    entry: &std::path::Path,
    files: &[yu_core::effect::nominal::syntax::SourceFile],
    mut controls: Option<&mut Controls>,
    images: impl FnOnce(&[svg::Formula<'_>]) -> Result<Vec<Option<String>>, String>,
) -> Result<String, String> {
    let labels = Index::read(commands)?;

    let mut out = HEADER.to_string();
    let mut formulas = Formulas {
        publishing: controls.is_some(),
        labels: Some(&labels),
        ..Default::default()
    };
    let mut point_fonts = super::scene::FontSizes::default();
    let mut boundary = spacing::Boundary::default();
    let mut open = None;
    let mut lists = list::Tree::default();
    let mut languages = language::Languages::default();
    let mut fill = false;
    let mut linked = false;
    let mut local_target = None;
    let mut previous_link = None;
    let mut aligned = false;
    let mut ink = [0u8; 3];
    let mut font = "serif";
    let mut block = String::new();
    let mut marker = String::new();
    let mut tag = String::new();
    let mut sites = Vec::<String>::new();
    let mut notes = Vec::new();
    let mut note_start = None;
    let mut examples = Vec::new();
    let mut lines = commands.lines().enumerate();
    while let Some((line, cmd)) = lines.next() {
        let target = cmd.strip_prefix("paper-setting ");
        let cmd = if let Some(query) = target {
            examples.push(query);
            lines.next().ok_or("missing inline paper example")?.1
        } else {
            cmd
        };
        let (op, value) = cmd.split_once(' ').unwrap_or((cmd, ""));
        let fail = || format!("invalid HTML command {} ({op})", line + 1);
        if linked
            && !matches!(
                op,
                "text" | "inline" | "plain-number" | "newline" | "end-link"
            )
        {
            return Err(fail());
        }
        let starts_block = matches!(
            op,
            "paragraph"
                | "section-level"
                | "item"
                | "list-end"
                | "display"
                | "align"
                | "sketch"
                | "drawing"
                | "graphic"
                | "grid"
        );
        if note_start.is_some() && (starts_block || matches!(op, "bottom" | "footnote-start")) {
            return Err(fail());
        }
        let breaks_inline = starts_block || matches!(op, "newline" | "glue");
        if fill && breaks_inline {
            out.push_str("</span>");
            fill = false;
        }
        if starts_block && let Some(tag) = open.take() {
            writeln!(out, "</{tag}>").unwrap();
        }
        if starts_block && lists.active() && op != "item" {
            lists
                .end(&mut out)
                .map_err(|message| format!("{}: {message}", fail()))?;
            if cmd == "list-end" {
                continue;
            }
        }
        if breaks_inline || matches!(op, "bottom" | "footnote-start" | "footnote-end") {
            boundary = spacing::Boundary::default();
        }
        let size = formulas.points;
        let pt = point_fonts.current().map_or(size as f32, |s| s.size);
        let style = format!(
            "color:rgb({} {} {});font-size:{pt}pt",
            ink[0], ink[1], ink[2]
        );
        let style = if matches!(op, "display" | "inline")
            && (value.contains("<mtext>")
                || value.contains("<mo form=")
                || value.contains(BINARY_MODULUS)
                || controls.is_some()
                    && value.contains(inputs::OPEN)
                    && (value.contains(r"\u003cmtext>") || value.contains(r"\u003cmo form=")))
        {
            format!("{style};--body:{font}")
        } else {
            style
        };
        let mut site = sites.last().cloned().unwrap_or_default();
        if let Some(query) = target {
            if controls.is_none() || !matches!(op, "inline" | "text") {
                return Err(fail());
            }
            write!(
                site,
                " data-paper-example='{}'",
                escape(query).replace('\'', "&#39;")
            )
            .unwrap();
        }
        match op {
            "column-separator" => {}
            "enter" => {
                let (_, span, file) =
                    super::origins::site(value, source, files).map_err(|_| fail())?;
                let mut attrs = format!(" data-source='{}:{}'", span.start, span.end);
                if let Some(file) = file {
                    // Published pages must not contain the local build directory.
                    let path = file
                        .strip_prefix(entry.parent().ok_or_else(fail)?)
                        .map_err(|_| fail())?;
                    let name = escape(path.to_str().ok_or_else(fail)?).replace('\'', "&#39;");
                    write!(attrs, " data-file='{name}'").unwrap();
                }
                sites.push(attrs);
            }
            "leave" => {
                sites.pop().ok_or_else(fail)?;
            }
            "language-start" => languages.push(value)?,
            "language-end" => languages.pop()?,
            "spacing" | "keep" | "whole" => {}
            "grid" => {
                write!(out, "<table{site} style='{style};font-family:{font}'>").unwrap();
                for row in super::panels::grid(value).map_err(|_| fail())? {
                    out.push_str("<tr>");
                    for cell in row {
                        write!(out, "<td>{}</td>", escape(&cell)).unwrap();
                    }
                    out.push_str("</tr>");
                }
                out.push_str("</table>");
            }
            "graphic" => {
                let g = super::scene::graphic::Graphic::parse(value)?;
                let width = if g.points > 0. {
                    format!("{}pt", g.points)
                } else {
                    format!("{}%", g.percent)
                };
                use super::scene::graphic::Height;
                let height = match g.height {
                    Height::Points(0.) => String::new(),
                    Height::Points(n) => format!("max-height:{n}pt;"),
                    Height::TextPercent(n) => format!("max-height:{n}vh;"),
                };
                writeln!(out, "<img{site} alt='' src='{}' style='display:block;margin:auto;max-width:100%;width:{width};{height}object-fit:contain'>",escape(g.name)).unwrap();
            }
            "drawing" => {
                if let Some(plan) = controls.as_deref_mut()
                    && value.contains("\t<yu-choices>")
                {
                    inputs::layers(plan, &mut out, value, &site, &style, font)
                } else {
                    drawing::write(&mut out, value, &site, &style, font)
                }
                .map_err(|message| format!("{}: {message}", fail()))?;
            }
            "sketch" => {
                let graph = super::panels::Sketch::read(value).map_err(|_| fail())?;
                write!(out,"<svg{site} style='{style};width:{}em' viewBox='0 0 {} {}' stroke='currentColor' stroke-width='{}'>",graph.w as f64/1000.,graph.w,graph.h,graph.stroke).unwrap();
                for [x, y, u, v] in graph.lines {
                    write!(out, "<line x1='{x}' y1='{y}' x2='{u}' y2='{v}'/>").unwrap();
                }
                out.push_str("</svg>");
            }
            "footnote-start" if open.is_some() => {
                let mark = value
                    .parse::<u32>()
                    .ok()
                    .filter(|n| *n > 0)
                    .ok_or_else(fail)?;
                let n = notes.len();
                write!(out, "<sup id='r{n}'{site}><a href='#n{n}'>{mark}</a></sup>").unwrap();
                note_start = Some(out.len());
                write!(
                    out,
                    "<p id='n{n}'{site} style='font-size:8pt'><a href='#r{n}'>{mark}</a> "
                )
                .unwrap();
            }
            "footnote-end" if value.is_empty() => {
                let start = note_start.take().ok_or_else(fail)?;
                out.push_str("</p>");
                notes.push(out.split_off(start));
            }
            "bottom" if open.is_some() => {
                let (pt, marker, text) =
                    super::scene::references::bottom(value).map_err(|_| fail())?;
                let n = notes.len();
                let mark = escape(marker);
                write!(out, "<sup id='r{n}'{site}><a href='#n{n}'>{mark}</a></sup>").unwrap();
                notes.push(format!(
                    "<p id='n{n}'{site} style='font-size:{pt}pt'><a href='#r{n}'>{mark}</a> {}</p>",
                    escape(text)
                ));
            }
            "ink" => {
                let mut fields = value.split_whitespace();
                for c in &mut ink {
                    *c = fields
                        .next()
                        .and_then(|s| s.parse().ok())
                        .ok_or_else(fail)?;
                }
            }
            "font-size" => point_fonts.start(value)?,
            "end-font-size" => point_fonts.end()?,
            "style" => {
                let (id, pt) = value.split_once(' ').ok_or_else(fail)?;
                formulas.face = id.parse().map_err(|_| fail())?;
                font = if id == "1" { "sans-serif" } else { "serif" };
                formulas.points = pt.parse::<u32>().map_err(|_| fail())?;
            }
            "block" => {
                let mut fields = value.split_whitespace();
                let align = match fields.next() {
                    Some("auto") if languages.current().is_some() => "justify",
                    Some("auto") => "start",
                    Some(a @ ("left" | "right" | "center" | "justify")) => a,
                    _ => return Err(fail()),
                };
                let mut dim = || {
                    fields
                        .next()
                        .and_then(|v| v.parse::<u32>().ok())
                        .ok_or_else(fail)
                };
                block = format!(
                    "text-align:{align};text-indent:{}pt;margin-top:{}pt",
                    dim()?,
                    dim()?
                );
            }
            "paragraph" | "section-level" | "item" => {
                if op != "paragraph" && !matches!(lines.next(), Some((_, "paragraph"))) {
                    return Err(fail());
                }
                // Only a section owns a heading element. Other headings
                // (theorems, captions) are inline within their paragraphs.
                let tag = if op == "section-level" {
                    let depth = value.parse::<usize>().map_err(|_| fail())?;
                    if depth == 0 {
                        return Err(fail());
                    }
                    ["h1", "h2", "h3", "h4", "h5", "h6"][depth.min(6) - 1]
                } else {
                    if op == "item" {
                        lists
                            .item(&mut out, value)
                            .map_err(|message| format!("{}: {message}", fail()))?;
                    }
                    "p"
                };
                if languages.current().is_some() {
                    write!(out, "<{tag} lang='en-US' style='{block};hyphens:auto'>").unwrap();
                } else {
                    write!(out, "<{tag} style='{block}'>").unwrap();
                }
                open = Some(tag);
            }
            "web-url" if open.is_some() && yu_core::typeset::web_address(value) => {
                let uri = escape(value).replace('\'', "&#39;");
                write!(out, "<a href='{uri}'>").unwrap();
                linked = true;
            }
            "text-link" if open.is_some() => {
                let label = labels.named(value)?;
                // One caption can cross source sites, styles and inline math.
                // Preserve those boundaries inside one keyboard stop. SVGs
                // occupy a slot until finish() and have no bytes in out yet.
                if previous_link == Some((label.command, out.len(), formulas.cells.len()))
                    && out.ends_with("</a>")
                {
                    out.truncate(out.len() - "</a>".len());
                } else {
                    write!(out, "<a href='#p{}'>", label.command).unwrap();
                }
                local_target = Some(label.command);
                linked = true;
            }
            "end-link" if linked => {
                out.push_str("</a>");
                previous_link = local_target
                    .take()
                    .map(|id| (id, out.len(), formulas.cells.len()));
                linked = false;
            }
            "ref-text" => {}
            "work-anchor" => marker = format!(" id='p{}'", labels.work(value)?.command),
            "parent-tag" | "end-tag" => {}
            "parent-anchor" | "anchor" => {
                marker = format!(" id='p{}'", labels.lookup(value)?.command)
            }
            "tag" | "plain-tag" => tag = escape(value),
            "heading" | "text" if open.is_some() => {
                boundary.text(&mut out, value, size);
                let el = if op == "heading" { "strong" } else { "span" };
                formulas.text(&mut out, value, |out, value| {
                    // Continuations keep the same source site and style. An
                    // anchor belongs to the first fragment only.
                    write!(
                        out,
                        "<{el}{marker}{site} style='{style};font-family:{font}'>{}</{el}>",
                        language::encode(
                            value,
                            languages.current().map(AsRef::as_ref),
                            |s| Ok(escape(s)),
                            "&shy;",
                            |word, _| format!(
                                "<span style='hyphens:manual;overflow-wrap:normal'>{word}</span>"
                            ),
                        )?
                    )
                    .unwrap();
                    marker.clear();
                    Ok(())
                })?;
            }
            "glue" if open.is_some() && value.starts_with("line-gap ") => {
                let gap = super::scene::line_gap::millipoints(
                    &value["line-gap ".len()..],
                    false,
                    point_fonts.current(),
                )
                .ok_or_else(fail)?;
                write!(
                    out,
                    "<span style='display:block;margin-top:{:.3}pt'></span>",
                    f64::from(gap) / 1000.
                )
                .unwrap();
            }
            "glue" if open.is_some() && value.starts_with("after-line ") => {
                let gap = super::scene::after_line(value).ok_or_else(fail)?;
                write!(
                    out,
                    "<span style='display:inline-block;height:calc(1lh + {:.3}pt);vertical-align:top'></span>",
                    f64::from(gap) / 1000.
                )
                .unwrap();
            }
            "glue" if open.is_some() && value.starts_with("rule ") => {
                let rule = super::scene::rule::Rule::read(value).ok_or_else(fail)?;
                let [r, g, b] = ink;
                write!(out,"<span style='display:inline-block;width:{}mm;height:{}mm;vertical-align:{}mm;background:rgb({r} {g} {b})'></span>",rule.width,rule.height,rule.raise).unwrap();
            }
            "glue" if open.is_some() => {
                // The browser owns line wrapping. Preserve natural widths
                // and float a trailing group when explicitly asked to fill.
                let glue = super::scene::glue(value).ok_or_else(fail)?;
                let width = f64::from(glue.width) * f64::from(size) / 1000.;
                if glue.stretch.limit.is_none() {
                    write!(
                        out,
                        "<span class='fill' style='float:right;margin-left:{width}pt'>"
                    )
                    .unwrap();
                    fill = true;
                } else {
                    write!(
                        out,
                        "<span{site} style='display:inline-block;width:{width}pt'></span>"
                    )
                    .unwrap();
                }
            }
            "newline" if open.is_some() => out.push_str("<br>"),
            "ref" | "named" | "citation" | "prefix-ref" | "auto-ref" | "number-ref"
            | "plain-number" | "plain-name" | "paren-ref" | "Cref" | "cref"
                if open.is_some() =>
            {
                for part in labels.parts(op, value)? {
                    let (text, target) = (part.text, part.target);
                    boundary.text(&mut out, &text, size);
                    if let Some(target) = target {
                        write!(
                            out,
                            "<a href='#p{}'{site} style='font-size:{pt}pt'>{}</a>",
                            target.command,
                            escape(&text)
                        )
                        .unwrap();
                    } else {
                        write!(
                            out,
                            "<span{site} style='font-size:{pt}pt'>{}</span>",
                            escape(&text)
                        )
                        .unwrap();
                    }
                }
            }
            "inline" if open.is_some() => {
                boundary.formula(&mut out);
                formulas.insert(
                    &mut out,
                    value,
                    false,
                    format!("{site} style='{style}'"),
                    linked,
                )?;
            }
            "align" if !aligned => {
                aligned = true;
                let rows = lines
                    .clone()
                    .take_while(|(_, s)| *s != "endalign")
                    .filter_map(|(_, s)| s.strip_prefix("display ")?.strip_prefix(LEFT_CELL));
                write!(out, "<div class='equations'{marker}{}>", pair_style(rows)).unwrap();
                marker.clear();
            }
            "intertext" if aligned => {
                write!(
                    out,
                    "<div class='intertext'{site} style='{style};font-family:{font}'>{}</div>",
                    escape(value)
                )
                .unwrap();
            }
            "endalign" if aligned => {
                aligned = false;
                out.push_str("</div>\n");
            }
            "display" if !aligned && value.starts_with("multline ") => {
                let table = value["multline ".len()..]
                    .strip_prefix(LEFT_CELL)
                    .and_then(|s| s.strip_suffix("</mtr></mtable>"))
                    .ok_or_else(fail)?;
                write!(out, "<div class='multline'{marker}{site}>").unwrap();
                let sep = format!("</mtr><mtr>{LEFT_CELL}");
                let mut rows = table.split(&sep).peekable();
                while let Some(row) = rows.next() {
                    if rows.peek().is_none() {
                        out.push_str("<div>");
                    }
                    formulas.alignment_row(&mut out, row, 1, "", &site, &style)?;
                }
                writeln!(out, "<span class='tag'>{tag}</span></div></div>").unwrap();
                tag.clear();
                marker.clear();
            }
            "display" if !aligned && value.starts_with("split ") => {
                // One display, destination and number for the entire group.
                let table = value["split ".len()..]
                    .strip_prefix(LEFT_CELL)
                    .and_then(|s| s.strip_suffix("</mtr></mtable>"))
                    .ok_or_else(fail)?;
                // Only outer cells carry alignment styles. Matrices in a
                // derivation have ordinary <mtd> cells and keep their rows.
                let boundary = format!("</mtr><mtr>{LEFT_CELL}");
                let rows = table.split(&boundary);
                write!(
                    out,
                    "<div class='equations derivation'{marker}{site}><div class='steps'{}>",
                    pair_style(rows.clone())
                )
                .unwrap();
                for row in rows {
                    formulas.alignment_row(&mut out, row, 1, "", &site, &style)?;
                }
                writeln!(out, "</div><span class='tag'>{tag}</span></div>").unwrap();
                tag.clear();
                marker.clear();
            }
            "display" => {
                if !aligned {
                    out.push_str("<div class='equations'>");
                }
                if aligned {
                    formulas.alignment_row(
                        &mut out,
                        value.strip_prefix(LEFT_CELL).ok_or_else(fail)?,
                        2,
                        &marker,
                        &site,
                        &style,
                    )?;
                } else {
                    formulas.math_cell(&mut out, value, &marker, &site, "", &style)?;
                }
                write!(out, "<span class='tag'{site}>{tag}</span>").unwrap();
                tag.clear();
                marker.clear();
                if !aligned {
                    out.push_str("</div>\n");
                }
            }
            _ => return Err(fail()),
        }
    }
    if fill {
        out.push_str("</span>");
    }
    if note_start.is_some() {
        return Err("unclosed footnote".into());
    }
    if let Some(tag) = open {
        writeln!(out, "</{tag}>").unwrap();
    }
    if lists.active() {
        lists.end(&mut out)?;
    }
    point_fonts.finish()?;
    languages.finish()?;
    if aligned || linked || !sites.is_empty() {
        return Err("unclosed HTML scope".into());
    }
    if !notes.is_empty() {
        out.push_str("<hr><aside>");
        for note in notes {
            out.push_str(&note);
        }
        out.push_str("</aside>");
    }
    out.push_str("</body></html>\n");
    let html = if let Some(controls) = controls.as_deref_mut()
        && formulas
            .cells
            .iter()
            .any(|f| f.content.contains(inputs::OPEN))
    {
        inputs::formulas(controls, formulas, out, images)?
    } else {
        let rendered = images(&formulas.cells)?;
        if rendered.len() != formulas.cells.len() {
            return Err("wrong number of HTML images".into());
        }
        formulas.finish(out, |_| rendered)
    };
    if let Some(controls) = controls {
        for query in examples {
            let values = inputs::check_example(controls, query)?;
            controls.examples.push(values);
        }
    }
    Ok(html)
}

fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}

const LEFT_CELL: &str = "<mtd style='text-align:right;padding-inline:0'>";

// Grid tracks belong to the entire display, even when the first row is
// short. Only the outer cells carry styles, so a matrix adds no tracks.
fn pair_style<'a>(rows: impl Iterator<Item = &'a str>) -> String {
    let extra = rows
        .map(|row| row.matches(LEFT_CELL).count())
        .max()
        .unwrap_or(0);
    if extra == 0 {
        String::new()
    } else {
        format!(" style='--pairs:{}'", extra + 1)
    }
}

struct Formulas<'a> {
    labels: Option<&'a Index<'a>>,
    face: usize,
    points: u32,
    publishing: bool,
    cells: Vec<svg::Formula<'a>>,
    positions: Vec<spacing::Slot>,
    opening: Option<std::ops::Range<usize>>,
}
impl Default for Formulas<'_> {
    fn default() -> Self {
        Self {
            labels: None,
            face: 0,
            points: 11,
            publishing: false,
            cells: Vec::new(),
            positions: Vec::new(),
            opening: None,
        }
    }
}
impl<'a> Formulas<'a> {
    fn insert(
        &mut self,
        out: &mut String,
        content: &'a str,
        display: bool,
        attrs: String,
        inside_link: bool,
    ) -> Result<(), String> {
        // With substitutions the complete cells are validated just before
        // the same batch is sent to the compositor.
        if !self.publishing || !content.contains(inputs::OPEN) {
            validate(content)?;
        }
        if content.contains("<mtext data-ref='") {
            // Native MathML keeps each number focusable, including two
            // different destinations in one script. An SVG of the whole
            // expression would leave no independent keyboard stops.
            let labels = self.labels.ok_or("missing reference index")?;
            let linked = linked_math(content, labels, inside_link)?;
            let mode = if display { "block" } else { "inline" };
            write!(
                out,
                "<math display='{mode}'{attrs}>{}</math>",
                accessible_math(&linked)
            )
            .unwrap();
        } else if content.is_empty() || content == "<mrow></mrow>" {
            let mode = if display { "block" } else { "inline" };
            write!(out, "<math display='{mode}'{attrs}>{content}</math>").unwrap();
        } else {
            let at = out.len();
            let group = self
                .opening
                .take()
                .filter(|range| !display && range.end == at)
                .unwrap_or(at..at);
            self.positions.push(spacing::Slot { at, attrs, group });
            self.cells.push(svg::Formula {
                content,
                display,
                face: self.face,
                points: self.points,
            });
        }
        Ok(())
    }

    fn finish(
        self,
        page: String,
        render: impl FnOnce(&[svg::Formula<'_>]) -> Vec<Option<String>>,
    ) -> String {
        if self.cells.is_empty() {
            return page;
        }
        let mut out = String::with_capacity(page.len());
        let mut from = 0;
        let images = render(&self.cells);
        for ((slot, cell), image) in self.positions.into_iter().zip(self.cells).zip(images) {
            let spacing::Slot { at, attrs, group } = slot;
            out.push_str(&page[from..group.start]);
            if !group.is_empty() {
                out.push_str("<span class='yu-keep'>");
                out.push_str(&page[group.start..at]);
            }
            formula_html(&mut out, cell, &attrs, image.as_deref());
            if !group.is_empty() {
                out.push_str(&page[at..group.end]);
                out.push_str("</span>");
            }
            from = group.end;
        }
        out.push_str(&page[from..]);
        out
    }

    fn alignment_row(
        &mut self,
        out: &mut String,
        row: &'a str,
        start: usize,
        marker: &str,
        site: &str,
        style: &str,
    ) -> Result<(), String> {
        let mut pairs = row.split(LEFT_CELL);
        let (left, right) = cells(pairs.next().unwrap())?;
        if right.is_none() && !row.contains(LEFT_CELL) {
            return self.math_cell(out, left, marker, site, "", style);
        }
        self.math_cell(out, left, marker, site, " class='lhs'", style)?;
        if let Some(right) = right {
            self.math_cell(out, right, "", site, " class='rhs'", style)?;
        }
        for (index, pair) in pairs.enumerate() {
            let (left, right) = cells(pair)?;
            let col = start + (index + 1) * 2;
            let lhs = format!("{style};grid-column:{col};margin-left:2em");
            self.math_cell(out, left, "", site, " class='lhs'", &lhs)?;
            if let Some(right) = right {
                let rhs = format!("{style};grid-column:{}", col + 1);
                self.math_cell(out, right, "", site, " class='rhs'", &rhs)?;
            }
        }
        Ok(())
    }

    fn math_cell(
        &mut self,
        out: &mut String,
        content: &'a str,
        marker: &str,
        site: &str,
        class: &str,
        style: &str,
    ) -> Result<(), String> {
        self.insert(
            out,
            content,
            true,
            format!("{marker}{site}{class} style='{style}'"),
            false,
        )
    }
}

fn linked_math(mut content: &str, labels: &Index<'_>, inside_link: bool) -> Result<String, String> {
    // Even a publishing cell has to pass validation before it enters
    // the HTML document. The link destination is a numeric command id.
    validate(content)?;
    let mut out = String::new();
    while let Some((before, rest)) = content.split_once("<mtext data-ref='") {
        let (kind, rest) = rest.split_once("'>").ok_or("invalid math reference")?;
        let (name, tail) = rest
            .split_once("</mtext>")
            .ok_or("unclosed math reference")?;
        if matches!(kind, "link" | "link-page") {
            let (key, caption) = name.split_once(' ').ok_or("missing math link caption")?;
            if caption.trim().is_empty() || caption.contains('<') {
                return Err("invalid math link caption".into());
            }
            let target = labels.named(key)?;
            if inside_link {
                write!(out, "{before}<mtext>{caption}</mtext>").unwrap();
                content = tail;
                continue;
            }
            // The caption is already escaped MathML text. The browser has
            // no paper folios and only the caption carries the destination.
            write!(
                out,
                "{before}<mtext><a href='#p{}'>{caption}</a></mtext>",
                target.command
            )
            .unwrap();
            content = tail;
            continue;
        }
        let op = match kind {
            "ref" | "ref*" | "text-ref" | "text-ref*" => "number-ref",
            "eqref" => "paren-ref",
            _ => return Err("unknown math reference".into()),
        };
        let (text, target) = labels.link(op, name)?;
        if inside_link || kind.ends_with('*') {
            write!(out, "{before}<mtext>{}</mtext>", escape(&text)).unwrap();
            content = tail;
            continue;
        }
        write!(
            out,
            "{before}<mtext><a href='#p{}'>{}</a></mtext>",
            target.command,
            escape(&text)
        )
        .unwrap();
        content = tail;
    }
    out.push_str(content);
    Ok(out)
}

fn formula_html(out: &mut String, cell: svg::Formula<'_>, attrs: &str, image: Option<&str>) {
    let display = if cell.display {
        " display='block'"
    } else {
        " display='inline'"
    };
    let content = accessible_math(cell.content);
    if let Some(image) = image {
        write!(
            out,
            "<span data-formula=''{attrs}>{image}<math{display}>{content}</math></span>"
        )
        .unwrap();
    } else {
        write!(out, "<math{display}{attrs}>{content}</math>").unwrap();
    }
}

// A plain "lim" would hide the direction of the limit from both
// assistive technology and the native MathML fallback. Keep the
// movable scripts outside the arrow or rule on the operator itself.
fn accessible_math(fragment: &str) -> std::borrow::Cow<'_, str> {
    const START: &str = "<mo form='prefix' movablelimits='true' class='var";
    let fragment = highlighted_math(fragment);
    if !fragment.contains(START) {
        return fragment;
    }
    let mut out = String::new();
    let mut rest = fragment.as_ref();
    while let Some((before, tail)) = rest.split_once(START) {
        let Some((variant, next)) = tail.split_once("'>lim</mo>") else {
            return fragment;
        };
        let (open, mark, close) = match variant {
            "projlim" => ("<munder accentunder='true'>", "←", "</munder>"),
            "injlim" => ("<munder accentunder='true'>", "→", "</munder>"),
            "liminf" => ("<munder accentunder='true'>", "_", "</munder>"),
            "limsup" => ("<mover accent='true'>", "¯", "</mover>"),
            _ => return fragment,
        };
        write!(out, "{before}{open}<mo form='prefix' movablelimits='true'>lim</mo><mo stretchy='true'>{mark}</mo>{close}").unwrap();
        rest = next;
    }
    out.push_str(rest);
    out.into()
}

// Only numeric values from the validated attribute enter the markup.
fn highlighted_math(fragment: &str) -> std::borrow::Cow<'_, str> {
    const OPEN: &str = "<mpadded data-yu='";
    if !fragment.contains(OPEN) {
        return fragment.into();
    }
    let mut out = String::new();
    let mut rest = fragment;
    while let Some((before, tail)) = rest.split_once(OPEN) {
        let Some((raw, next)) = tail.split_once("'>") else {
            return fragment.into();
        };
        let Some(style) = super::scene::Highlight::parse(raw) else {
            return fragment.into();
        };
        let [r, g, b] = style.ink;
        let [i, j, k] = style.fill;
        let pad = f64::from(style.pad) / 1000.;
        let weight = if style.heavy { ";font-weight:bold" } else { "" };
        write!(out, "{before}<mpadded width='+{w}pt' height='+{pad}pt' depth='+{pad}pt' lspace='{pad}pt' style='color:rgb({r},{g},{b});background-color:rgb({i},{j},{k}){weight}'>", w=2.*pad).unwrap();
        rest = next;
    }
    out.push_str(rest);
    out.into()
}

fn cells(row: &str) -> Result<(&str, Option<&str>), String> {
    let left = row
        .strip_suffix("</mtd>")
        .ok_or("invalid alignment cells")?;
    Ok(
        match left.split_once("</mtd><mtd style='text-align:left;padding-inline:0'>") {
            Some((a, b)) => (a, Some(b)),
            None => (left, None),
        },
    )
}

// Only the fixed math tags and exact attribute literals emitted by the template may
// cross into HTML markup. In particular, never splice raw user HTML.
fn validate(fragment: &str) -> Result<(), String> {
    let mut stack = Vec::new();
    // Only nested math tables remain after splitting display alignment rows.
    let mut tables = Vec::<(Option<usize>, usize, Option<usize>)>::new();
    for part in fragment.split('<').skip(1) {
        // The fixed math spaces are empty elements. Consume their complete
        // spelling so no extra attributes or text enter the fragment.
        if matches!(
            part,
            "mspace width='0.166667em'/>"
                | "mspace width='0.222222em'/>"
                | "mspace width='0.277778em'/>"
                | "mspace width='0.333333em'/>"
                | "mspace width='0.333333em' class='word'/>"
                | "mspace width='0.444444em'/>"
                | "mspace width='0.666667em'/>"
                | "mspace width='-0.166667em'/>"
                | "mspace width='1em'/>"
                | "mspace width='2em'/>"
        ) || part
            .strip_prefix("mspace data-hspace='")
            .and_then(|s| s.strip_suffix("'/>"))
            .and_then(|s| s.split_once("' width='"))
            .and_then(|(data, width)| super::scene::array::horizontal_space(data, width))
            .is_some()
        {
            if matches!(
                stack.last().copied(),
                Some("mtable" | "mtr" | "mi" | "mo" | "mn" | "mtext")
            ) {
                return Err("unexpected MathML space".into());
            }
            continue;
        }
        let (tag, _) = part.split_once('>').ok_or("unclosed MathML element")?;
        let array = tag
            .strip_prefix("mtable data-array='")
            .and_then(|s| s.strip_suffix('\''))
            .and_then(super::scene::array::Array::read);
        let row_gap = tag
            .strip_prefix("mtr data-rowgap='")
            .and_then(|s| s.strip_suffix('\''))
            .and_then(super::scene::array::row_gap);
        let span = tag
            .strip_prefix("mtd columnspan='")
            .and_then(|s| s.strip_suffix('\''))
            .and_then(yu_syntax::yumark_array::span);
        if let Some(end) = tag.strip_prefix('/') {
            if stack.pop() != Some(end) {
                return Err("unmatched MathML close".into());
            }
            if end == "mtr" {
                let (width, cols, left) = tables.last_mut().ok_or("unexpected matrix row")?;
                if *width.get_or_insert(*cols) != *cols {
                    return Err("unequal matrix row lengths".into());
                }
                if let Some(n) = left {
                    *n = n.checked_sub(1).ok_or("extra array row")?;
                }
                *cols = 0;
            } else if end == "mtable" {
                if let Some((_, _, Some(1..))) = tables.pop() {
                    return Err("missing array row".into());
                }
            }
        } else if matches!(
            tag,
            "mrow"
                | "mrow class='sans'"
                | "mrow class='bin'"
                | "mrow class='paired'"
                | "mrow class='infer'"
                | "mo class='varnothing'"
                | "mo class='dots'"
                | "mo lspace='0.111111em' rspace='0.333333em'"
                | BINARY_MODULUS
                | "mo lspace='0.555556em' rspace='0.555556em'"
                | "mtable class='premises'"
                | "mover accent='true'"
                | "munder accentunder='true'"
                | "mo stretchy='true'"
                | "mo stretchy='false'"
                | "mo fence='false'"
                | "mo fence='true' stretchy='true'"
                | "mo separator='true' stretchy='true' lspace='0em' rspace='0em'"
                | "mo minsize='1.2em' maxsize='1.2em'"
                | "mo minsize='1.8em' maxsize='1.8em'"
                | "mo minsize='2.4em' maxsize='2.4em'"
                | "mo minsize='3em' maxsize='3em'"
                | "mo class='brace' stretchy='true'"
                | "mo class='wide' stretchy='true'"
                | "mi mathvariant='script'"
                | "mi mathvariant='normal'"
                | "mi class='normal'"
                | "mover accent='false'"
                | "munder accentunder='false'"
                | "mo form='prefix' movablelimits='true'"
                | "mo form='prefix' movablelimits='true' class='varprojlim'"
                | "mo form='prefix' movablelimits='true' class='varinjlim'"
                | "mo form='prefix' movablelimits='true' class='varliminf'"
                | "mo form='prefix' movablelimits='true' class='varlimsup'"
                | "mo form='prefix' movablelimits='false'"
                | "munder"
                | "mover"
                | "munderover"
                | "mi"
                | "mo"
                | "mn"
                | "msup"
                | "msub"
                | "msubsup"
                | "mrow displaystyle='true' scriptlevel='0'"
                | "mrow displaystyle='false' scriptlevel='0'"
                | "mrow displaystyle='false' scriptlevel='1'"
                | "mrow displaystyle='false' scriptlevel='2'"
                | "menclose notation='box'"
                | "menclose notation='updiagonalstrike'"
                | "mfrac linethickness='0'"
                | "mfrac"
                | "msqrt"
                | "mtext"
                | "mtext data-ref='ref'"
                | "mtext data-ref='ref*'"
                | "mtext data-ref='text-ref'"
                | "mtext data-ref='text-ref*'"
                | "mtext data-ref='link'"
                | "mtext data-ref='link-page'"
                | "mtext data-ref='eqref'"
                | "mtable"
                | "mtable data-smallmatrix='true'"
                | "mtable columnalign='left'"
                | "mtable columnalign='right left'"
                | "mtable columnalign='right left' data-ams-split='true'"
                | "mtable columnalign='center'"
                | "mtable columnalign='center' scriptlevel='1'"
                | "mtable columnalign='left' scriptlevel='1'"
                | "mtr"
                | "mtd"
        ) || array.is_some()
            || row_gap.is_some()
            || span.is_some() && tables.last().is_some_and(|t| t.2.is_some())
            || tag
                .strip_prefix("mpadded data-yu='")
                .and_then(|s| s.strip_suffix('\''))
                .and_then(super::scene::Highlight::parse)
                .is_some()
        {
            let name = tag.split_once(' ').map_or(tag, |(name, _)| name);
            match name {
                "mtable" => tables.push((
                    array.as_ref().map(|a| a.columns),
                    0,
                    array.map(|a| a.edges.len() - 1),
                )),
                "mtr" if stack.last() != Some(&"mtable") => {
                    return Err("unexpected matrix row".into());
                }
                "mtd" if stack.last() != Some(&"mtr") => {
                    return Err("unexpected matrix cell".into());
                }
                "mtd" => tables.last_mut().ok_or("unexpected matrix cell")?.1 += span.unwrap_or(1),
                _ => {}
            }
            stack.push(name);
        } else {
            return Err(format!("unsupported MathML element {tag}"));
        }
    }
    if !stack.is_empty() {
        return Err("unclosed MathML".into());
    }
    Ok(())
}

#[test]
fn footnote_links_are_reciprocal_and_keep_body_links_inside_the_note() {
    let render = |s: &str| render_commands(s, "", std::path::Path::new("index.yu"), &[]);
    let head = "paragraph\ntext Before\nfootnote-start 7\n";
    let html = render(&format!(
        "{head}web-url https://example.org/\ntext Text & link\nend-link\nfootnote-end\ntext After"
    ))
    .unwrap();
    assert!(
        html.contains("<a href='#n0'>7</a>") && html.contains("<a href='#r0'>7</a>"),
        "{html}"
    );
    assert!(
        html.find("After").unwrap() < html.find("https://example.org/").unwrap(),
        "{html}"
    );
    assert!(html.contains("Text &amp; link"));
    for invalid in [
        "text no end",
        "paragraph\nfootnote-end",
        "footnote-start 4\nfootnote-end\nfootnote-end",
    ] {
        assert!(render(&format!("{head}{invalid}")).is_err());
    }
}

#[test]
fn a_composite_caption_is_one_focus_stop_and_a_plain_folio_has_none() {
    let commands = concat!(
        "paragraph\nanchor section here\nheading 1. Here\n",
        "paragraph\nanchor section there\nheading 2. There\n",
        "paragraph\nplain-name there\ntext Before\n",
        "text-link there\ntext 第\nend-link\n",
        "text-link there\nplain-number here\nend-link\n",
        "text-link there\ntext 節の補足\nend-link\n",
        "text-link there\ninline <mtext data-ref='ref'>here</mtext>\nend-link\n",
        "inline <mi>x</mi>\ntext-link there\ntext Again\nend-link\n",
    );
    let html = render_commands(commands, "", std::path::Path::new("index.yu"), &[]).unwrap();
    assert_eq!(html.matches("<a href='#p5'>").count(), 2, "{html}");
    assert!(!html.contains("<a href='#p2'>"), "{html}");
    assert!(html.contains("2. There</span>") && html.contains("<mtext>1</mtext>"));
    let (_, first) = html.split_once("<a href='#p5'>").unwrap();
    let (caption, _) = first.split_once("</a>").unwrap();
    for word in ["第", ">1</span>", "節の補足", "<math"] {
        assert!(caption.contains(word), "{caption}");
    }
}

#[test]
fn formula_links_point_at_independent_forward_labels_without_copying_markup() {
    let labels=Index::read("paragraph\nanchor section sec\nheading 1. Proof\nanchor equation later\ntag (10)\ndisplay x\n").unwrap();
    let link = "<mtext data-ref='ref'>sec</mtext><mo>,</mo><mtext data-ref='eqref'>later</mtext>";
    assert_eq!(
        linked_math(link, &labels, false).unwrap(),
        "<mtext><a href='#p2'>1</a></mtext><mo>,</mo><mtext><a href='#p4'>(10)</a></mtext>"
    );
    assert!(linked_math("<mtext data-ref='ref'>missing</mtext>", &labels, false).is_err());
    assert_eq!(
        linked_math(
            "<mtext data-ref='link-page'>later A &amp; B</mtext>",
            &labels,
            false
        )
        .unwrap(),
        "<mtext><a href='#p4'>A &amp; B</a></mtext>"
    );
    assert!(
        linked_math(
            "<mtext data-ref='link'>sec <mi>x</mi></mtext>",
            &labels,
            false
        )
        .is_err()
    );
    assert_eq!(
        linked_math("<mtext data-ref='text-ref*'>sec</mtext>", &labels, false).unwrap(),
        "<mtext>1</mtext>"
    );
    assert!(
        linked_math(
            "<mtext data-ref='ref' href='bad'>sec</mtext>",
            &labels,
            false
        )
        .is_err()
    );
    assert!(linked_math("<mtext data-ref='ref'>sec</mtext><script/>", &labels, false).is_err());
}

#[test]
fn only_fixed_empty_math_spaces_cross_into_html() {
    validate("<mspace data-hspace='38000 1' width='38mm'/>").unwrap();
    assert!(validate("<mspace data-hspace='38000 1' width='38em'/>").is_err());
    assert!(validate("<mspace data-hspace='38000 1' width='38mm' onclick='x'/>").is_err());
    validate("<mspace width='0.333333em' class='word'/>").unwrap();
    assert!(validate("<mspace width='0.333333em' class='other'/>").is_err());
    let content = "<mrow><mi>x</mi><mspace width='1em'/><mo>↦</mo><mspace width='2em'/><mi>y</mi><mspace width='0.222222em'/><mspace width='0.277778em'/><mspace width='-0.166667em'/></mrow>";
    let mut cells = Formulas::default();
    let mut page = String::new();
    cells
        .insert(&mut page, content, false, String::new(), false)
        .unwrap();
    let page = cells.finish(page, |_| vec![Some("<svg/>".into())]);
    assert!(page.contains(&format!("<math display='inline'>{content}</math>")));
    for fragment in [
        "<mspace/>",
        "<mspace width='3em'/>",
        "<mspace width='1em' onclick='x'/>",
        "<mspace width='2em'></mspace>",
        "<mspace width='1em'/>extra",
        "<mspace width='1em'/></mspace>",
        "<mi><mspace width='1em'/></mi>",
    ] {
        assert!(validate(fragment).is_err(), "{fragment}");
    }
}

#[test]
fn binary_operator_accepts_only_its_own_attribute() {
    let atom = "<mrow class='bin'><mo>△</mo></mrow>";
    assert!(validate(atom).is_ok());
    assert!(validate(&atom.replace("class=", "style=")).is_err());
}

#[test]
fn binary_modulus_accepts_only_the_fixed_operator_spacing() {
    let operator = "<mo lspace='0.277778em' rspace='0.277778em'>mod</mo>";
    assert!(validate(operator).is_ok());
    assert!(validate(&operator.replacen("0.277778", "2", 1)).is_err());
    assert!(validate(&operator.replace("rspace", "style")).is_err());
}

#[test]
fn ordinary_bars_and_middle_delimiters_keep_their_generated_attributes() {
    let group = concat!(
        "<mrow><mo fence='true' stretchy='true'>{</mo><mrow><mi>x</mi></mrow>",
        "<mo separator='true' stretchy='true' lspace='0em' rspace='0em'>|</mo>",
        "<mrow><mi>y</mi></mrow><mo fence='true' stretchy='true'>}</mo></mrow>"
    );
    assert!(validate(group).is_ok());
    assert!(validate("<mo fence='false'>‖</mo>").is_ok());
    assert!(validate(&group.replace("0em", "1em")).is_err());
    assert!(validate(&group.replace("fence=", "title='x' fence=")).is_err());
    assert!(validate(&group.replace("separator=", "style='x' separator=")).is_err());
}

#[test]
fn sized_delimiters_and_enclosed_scripts_accept_only_template_forms() {
    for size in ["1.2em", "1.8em", "2.4em", "3em"] {
        let bar = format!("<mo minsize='{size}' maxsize='{size}'>∣</mo>");
        assert!(validate(&bar).is_ok());
        assert!(validate(&bar.replacen(size, "1em", 1)).is_err());
    }
    let group = concat!(
        "<menclose notation='box'><mrow displaystyle='false' scriptlevel='1'>",
        "<menclose notation='updiagonalstrike'><mi>x</mi></menclose>",
        "</mrow></menclose>"
    );
    assert!(validate(group).is_ok());
    assert!(validate(&group.replace("level='1'", "level='2'")).is_ok());
    assert!(validate(&group.replace("level='1'", "level='3'")).is_err());
    assert!(validate(&group.replace("box", "box' style='x")).is_err());
}

#[test]
fn accept_only_known_math_accent_attributes() {
    assert!(
        validate("<mover accent='true'><mi>x</mi><mo stretchy='false'>\u{302}</mo></mover>")
            .is_ok()
    );
    assert!(
        validate("<munder accentunder='true'><mi>x</mi><mo stretchy='true'>_</mo></munder>")
            .is_ok()
    );
    assert!(validate("<mover accent='true' title='x'></mover>").is_err());
    assert!(validate("<mo stretchy='true' onclick='x'></mo>").is_err());
}

#[test]
fn left_aligned_stack_stays_in_one_display_cell() {
    let stack = concat!(
        "<mrow><mtable columnalign='left'>",
        "<mtr><mtd><mrow><mi>a</mi></mrow></mtd></mtr>",
        "<mtr><mtd><mrow><mi>b</mi></mrow></mtd></mtr>",
        "</mtable></mrow>"
    );
    let row = format!("{stack}</mtd>");
    let mut page = String::new();
    let mut formulas = Formulas::default();
    formulas
        .alignment_row(&mut page, &row, 2, "", "", "")
        .unwrap();
    let page = formulas.finish(page, |cells| {
        assert_eq!(cells.len(), 1);
        assert_eq!(cells[0].content, stack);
        vec![None]
    });
    assert_eq!(
        page,
        format!("<math display='block' style=''>{stack}</math>")
    );
}

#[test]
fn smallmatrix_accepts_only_the_generated_marker() {
    let table = "<mtable data-smallmatrix='true'><mtr><mtd><mi>a</mi></mtd></mtr></mtable>";
    assert!(validate(table).is_ok());
    assert!(validate(&table.replace("true", "false")).is_err());
    assert!(validate(&table.replace("true", "true' scriptlevel='1")).is_err());
}

#[test]
fn variant_limits_have_standard_mathml_accents() {
    for (name, mark) in [
        ("varprojlim", "←"),
        ("varinjlim", "→"),
        ("varliminf", "_"),
        ("varlimsup", "¯"),
    ] {
        let input = format!(
            "<munder><mo form='prefix' movablelimits='true' class='{name}'>lim</mo><mi>n</mi></munder>"
        );
        validate(&input).unwrap();
        let html = accessible_math(&input);
        assert!(
            html.contains(&format!("<mo stretchy='true'>{mark}</mo>")),
            "{html}"
        );
        assert!(html.ends_with("<mi>n</mi></munder>"));
        assert!(!html.contains("class="));
        assert!(validate(&input.replace(name, "unsupported")).is_err());
    }
}

#[test]
fn paired_smallmatrix_retains_its_fences_in_accessible_math() {
    let table = "<mtable data-smallmatrix='true'><mtr><mtd><mi>a</mi></mtd></mtr></mtable>";
    let fence = |c| format!("<mo fence='true' stretchy='true'>{c}</mo>");
    for (left, right) in [('(', ')'), ('[', ']'), ('{', '}'), ('|', '|'), ('‖', '‖')] {
        let content = format!(
            "<mrow class='paired'><mrow>{}{table}{}</mrow></mrow>",
            fence(left),
            fence(right)
        );
        let mut cells = Formulas::default();
        let mut page = String::new();
        cells
            .insert(&mut page, &content, false, String::new(), false)
            .unwrap();
        let page = cells.finish(page, |_| vec![Some("<svg/>".into())]);
        assert!(page.contains(&format!("<math display='inline'>{content}</math>")));
        assert!(validate(&content.replace("class='paired'", "class='paired' style='x'")).is_err());
    }
}

#[test]
fn nested_matrices_keep_independent_row_lengths() {
    let inner = "<mtable><mtr><mtd></mtd><mtd></mtd></mtr></mtable>";
    let outer = format!("<mtable><mtr><mtd>{inner}</mtd></mtr><mtr><mtd></mtd></mtr></mtable>");
    assert!(validate(&outer).is_ok());
    assert_eq!(
        validate(&outer.replace(inner, "</mtd><mtd>")).unwrap_err(),
        "unequal matrix row lengths"
    );
}

#[test]
fn alignment_tracks_are_shared_and_validate_every_cell() {
    let matrix = "<mtable><mtr><mtd></mtd><mtd></mtd></mtr></mtable>";
    let first = "<mi>a</mi></mtd><mtd style='text-align:left;padding-inline:0'><mn>1</mn></mtd>";
    let row = format!("{first}{LEFT_CELL}{first}{LEFT_CELL}{matrix}</mtd>");
    assert_eq!(
        pair_style([first, &row, first].into_iter()),
        " style='--pairs:3'"
    );
    let mut html = String::new();
    let mut formulas = Formulas::default();
    formulas
        .alignment_row(&mut html, &row, 2, " id='p1'", "", "")
        .unwrap();
    let mut html = formulas.finish(html, |cells| {
        assert_eq!(cells.len(), 5);
        vec![Some("<svg/>".to_string()), None, None, None, None]
    });
    assert!(html.starts_with("<span data-formula='' id='p1' class='lhs' style=''><svg/><math display='block'><mi>a</mi></math></span>"));
    assert!(html.contains("<math display='block' class='rhs' style=''><mn>1</mn></math>"));
    assert_eq!(html.matches("id='p1'").count(), 1);
    assert_eq!(html.matches("class='lhs'").count(), 3);
    assert_eq!(html.matches("class='rhs'").count(), 2);
    assert!(html.contains("grid-column:6;margin-left:2em"));
    assert!(html.contains(matrix));
    let bad = row.replace(matrix, "<script></script>");
    assert!(
        Formulas::default()
            .alignment_row(&mut html, &bad, 1, "", "", "")
            .is_err()
    );
}

#[cfg(test)]
mod tests;

#[test]
fn math_highlights_have_bounded_colors_and_accessible_padding() {
    let fragment = "<mpadded data-yu='2500 1 2 3 4 5 6 1'><mi>x</mi></mpadded>";
    validate(fragment).unwrap();
    let html = accessible_math(fragment);
    assert!(html.contains("lspace='2.5pt'") && html.contains("width='+5pt'"));
    assert!(html.contains("color:rgb(1,2,3);background-color:rgb(4,5,6);font-weight:bold"));
    assert!(!html.contains("data-yu"));
    for value in ["-1", "256", "1 1", "red", "0' id='x"] {
        assert!(validate(&fragment.replace(" 3 ", &format!(" {value} "))).is_err());
    }
}
