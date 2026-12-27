//! One reviewable section. No expansion, file lookup, or evaluation.
//! All locations are half-open UTF-8 byte ranges in the original buffers.
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

use super::tex_map::math::{Formula, Math};
mod beamer;
mod formula;
mod inline;
mod letters;
mod macros;
pub(super) use macros::{Alias, direct_declarations, inner_decl, macro_name, previous_macro_name};
mod math;
mod scan;
mod slides;

#[derive(Clone, Serialize)]
struct Section<'a> {
    title: &'a str,
    start: usize,
    end: usize,
    level: usize,
}

// TeX labels may contain punctuation, active characters or arbitrary
// commands. Only a short ASCII name can enter a Yumark label slot. Keep
// the exact source key in the map, and assign distinct names even when
// two different keys normalize to the same string.
#[derive(Default)]
struct Targets {
    used: BTreeSet<String>,
    next: BTreeMap<String, usize>,
}

impl Targets {
    fn assign(&mut self, key: Option<&str>, prefix: &str) -> String {
        // A label declares a handle in the file's scope. Bare names like
        // "result", "label" or "theorem" would shadow imported bindings.
        let name = key
            .filter(|key| {
                !key.is_empty()
                    && key.len() <= 64
                    && key
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b"_-:.".contains(&b))
            })
            .map(|key| key.replace([':', '-', '.'], "_"))
            .unwrap_or_else(|| "item".to_owned());
        let base = match name.split_once('_') {
            Some((
                "eq" | "fig" | "tab" | "tbl" | "thm" | "sec" | "def" | "lem" | "prop" | "rem"
                | "chap" | "cor" | "frm" | "ex" | "subsec" | "ref",
                rest,
            )) if !rest.is_empty() && name != "eq_name" => name,
            _ => format!("{prefix}_{name}"),
        };
        if self.used.insert(base.clone()) {
            return base;
        }
        let n = self.next.entry(base.clone()).or_insert(2);
        loop {
            let candidate = format!("{base}_{n}");
            *n += 1;
            if self.used.insert(candidate.clone()) {
                return candidate;
            }
        }
    }
}

pub(super) fn render(
    tex: &str,
    selected: Option<usize>,
    whole: bool,
) -> Result<Value, &'static str> {
    let (preamble, document, sections) = scan::sections(tex);
    let section = if whole {
        document
    } else if let Some(at) = selected {
        sections
            .into_iter()
            .find(|s| s.start == at)
            .ok_or("unknown section offset")?
    } else {
        return Ok(json!({"sections": sections}));
    };
    let at = section.start;
    let mut blocks = scan::blocks(&tex[at..section.end]);
    if blocks.is_empty() {
        return Err("empty section");
    }
    let slides = whole && blocks.iter().any(slides::is_frame);
    let english = preamble
        .lines()
        .find_map(|line| {
            let tail = line.trim_start().strip_prefix(r"\documentclass")?;
            let (options, rest) = scan::group(tail, '[', ']').unwrap_or(("", tail));
            let (class, _) = scan::group(rest, '{', '}')?;
            Some(
                matches!(
                    class.trim(),
                    "article"
                        | "book"
                        | "report"
                        | "amsart"
                        | "amsbook"
                        | "IEEEtran"
                        | "revtex4"
                        | "revtex4-1"
                        | "revtex4-2"
                ) || options.split(',').any(|s| s.trim() == "english"),
            )
        })
        .unwrap_or(false);
    let renderer = || Renderer {
        tex,
        english,
        catalog: macros::Catalog::read(preamble),
        style: beamer::Style::read(preamble),
        presentation: slides,
        ..Renderer::default()
    };
    let mut render = renderer();
    let equations: Vec<_> = blocks
        .iter_mut()
        .map(|b| {
            if slides || b.kind != "equation" {
                return None;
            }
            let translated = render.catalog.equation(b.text);
            b.numbered = translated.is_ok();
            Some(translated)
        })
        .collect();
    let mut targets = Targets::default();
    for block in &mut blocks {
        let frame = slides && slides::is_frame(block);
        if frame {
            block.label = slides::frame_label(block);
        }
        if let Some(key) = block.label {
            render
                .labels
                .entry(key)
                .and_modify(|v| *v = None)
                .or_insert_with(|| {
                    if frame {
                        Some(targets.assign(Some(key), "frm"))
                    } else {
                        (!slides && block.numbered).then(|| {
                            let kind = match block.statement.unwrap_or(block.kind) {
                                "equation" => "eq",
                                "theorem" => "thm",
                                "definition" => "def",
                                "lemma" => "lem",
                                "corollary" => "cor",
                                "proposition" => "prop",
                                "remark" => "rem",
                                "example" | "exercise" => "ex",
                                _ if block.level > 0 => "sec",
                                _ => "ref",
                            };
                            targets.assign(Some(key), kind)
                        })
                    }
                });
        }
    }
    if slides && tex.contains(r"\begin{equation}") {
        // The frame scanner already knows what was quoted, commented out
        // or kept literal. Only actual successful displays may own links.
        let mut probe = renderer();
        let mut scratch = String::new();
        for b in blocks
            .iter()
            .filter(|b| slides::is_frame(b) && b.original.contains(r"\begin{equation}"))
        {
            scratch.clear();
            probe.slide_block(&mut scratch, b);
        }
        for f in probe.formulas.iter().filter(|f| f.kind == "equation") {
            let raw = &tex[f.span.start..f.span.end];
            let Some(display) = math::delimited(raw) else {
                continue;
            };
            let (label, _) = slides::equation_label(display.inner);
            let id = targets.assign(label, "eq");
            if let Some(key) = label {
                render
                    .labels
                    .entry(key)
                    .and_modify(|v| *v = None)
                    .or_insert_with(|| f.reason.is_none().then(|| id.clone()));
            }
            if f.reason.is_none() {
                if let Some(key) = label {
                    render.equation_keys.insert(key);
                }
                render.slide_equations.insert(f.span.start, (label, id));
            }
        }
    }
    let mut items = Vec::new();
    let mut body = String::new();
    for (block, equation) in blocks.into_iter().zip(equations) {
        render.item = items.len();
        let start = body.len();
        let label = block.label.and_then(|k| render.labels[k].clone());
        if slides {
            render.slide_block(&mut body, &block);
        } else {
            render.block(&mut body, &block, label.as_deref(), section.level, equation);
        }
        body.push_str("\n\n");
        let mut item = json!({
            "start":at+block.start, "end":at+block.start+block.original.len(),
            "yu_start":start, "yu_end":body.len(), "kind":block.kind,
            "original":block.original,
        });
        if slides && slides::is_frame(&block) {
            item["kind"] = json!("frame");
            let lo = at + block.start;
            let anchors: Vec<_> = render
                .slide_equations
                .range(lo..lo + block.original.len())
                .map(|(_, (key, id))| json!({"label":key,"target":id}))
                .collect();
            if !anchors.is_empty() {
                item["equations"] = json!(anchors);
            }
        }
        if let Some(k) = block.label {
            item["label"] = json!(k);
            item["target"] = json!(label);
            if label.is_none() {
                render.review.insert("unresolved label");
            }
        }
        if !render.review.is_empty() {
            item["review"] = json!(render.review);
            render.review.clear();
        }
        items.push(item);
    }
    let mut source = String::from(
        "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::*\nuse std::mark::ams::theorem::*\nuse std::mark::bibliography::*\nuse std::mark::article::*\n",
    );
    if !render.ams.is_empty() {
        // The standard module loader needs a glob to load this submodule.
        // Select its used functions explicitly, as in std::mark::ams.
        source.push_str("use std::mark::ams::math::{*, ");
        source.push_str(&render.ams.into_iter().collect::<Vec<_>>().join(", "));
        source.push_str("}\n");
    }
    if slides {
        source.push_str("use std::mark::beamer::*\n");
    }
    source.push_str("use std::mark::print::*\n\n");
    let definitions = render.catalog.emit(&mut source, &render.formulas);
    if !render.keys.is_empty() {
        source.push_str("my references = [\n");
        for key in &render.keys {
            source.push_str(&format!("    entry \"{key}\" \"[TeX] {key}\",\n"));
        }
        source.push_str("]\n");
        if slides {
            body.push_str("\\slide[References]{\n\\bibliography(references)\n}\n");
        } else {
            body.push_str("\\bibliography(references)\n");
        }
    }
    if slides {
        source.push_str(&render.style.writer());
        source.push_str(" manuscript::get()\n\n...\n\n");
    } else if whole {
        source.push_str("article(manuscript::get())\n\n...\n\n");
    } else {
        source.push_str("write_article manuscript::get()\n\n...\n\n");
    }
    for item in &mut items {
        for key in ["yu_start", "yu_end"] {
            item[key] = json!(source.len() + item[key].as_u64().unwrap() as usize);
        }
    }
    let math = Math {
        definitions,
        formulas: render.formulas,
    }
    .finish(source.len());
    source.push_str(&body);
    let mut map = json!({"section":section,"items":items,"citation_keys":render.keys,"math":math});
    if !render.unresolved.is_empty() {
        map["unresolved_references"] = json!(render.unresolved);
    }
    Ok(json!({"source":source,"map":map}))
}

#[derive(Default)]
struct Renderer<'a> {
    tex: &'a str,
    english: bool,
    catalog: macros::Catalog<'a>,
    style: beamer::Style,
    item: usize,
    formulas: Vec<Formula>,
    labels: BTreeMap<&'a str, Option<String>>,
    presentation: bool,
    equation_keys: BTreeSet<&'a str>,
    slide_equations: BTreeMap<usize, (Option<&'a str>, String)>,
    keys: BTreeSet<String>,
    unresolved: BTreeSet<String>,
    review: BTreeSet<&'static str>,
    ams: BTreeSet<&'static str>,
}

impl Renderer<'_> {
    fn block(
        &mut self,
        out: &mut String,
        b: &scan::Block<'_>,
        label: Option<&str>,
        level: usize,
        equation: Option<Result<formula::Translation, String>>,
    ) {
        let id = label.map(|k| format!(":{k}")).unwrap_or_default();
        if b.level > 0 {
            if b.numbered {
                out.push_str(&"#".repeat(b.level.saturating_sub(level) + 1));
                out.push_str(&id);
                out.push(' ');
            } else {
                // Article headings always count. Preserve the unnumbered
                // title as text instead of shifting all later counters.
                self.review.insert("unnumbered heading");
            }
            if let Some(title) = self.plain_letters(b.text) {
                out.push_str(&title);
            } else {
                out.push_str("TeX\n\n");
                self.literal_with_math(out, b.text, "heading");
            }
            if let Some(extra) = b.title {
                out.push_str("\n\n");
                self.inline(out, extra);
            }
        } else if let Some(name) = b.statement {
            let argument = b.numbered || name == "proof";
            if argument {
                out.push_str(&format!("\\{name}{id}"));
            } else {
                // The draft uses the Japanese article class. A starred
                // statement must not advance its next numbered neighbour.
                out.push_str(match name {
                    "definition" => "定義　",
                    "theorem" => "定理　",
                    "lemma" => "補題　",
                    "proposition" => "命題　",
                    "corollary" => "系　",
                    "remark" => "注意　",
                    "example" => "例　",
                    "exercise" => "演習　",
                    _ => unreachable!("known statement"),
                });
            }
            let indented = argument && b.body_on_next_line;
            if argument && !indented {
                out.push_str("{\n");
            }
            let start = out.len();
            let first = self.formulas.len();
            if let Some(title) = b.title {
                out.push('（');
                self.inline(out, title);
                out.push_str("） ");
            }
            self.inline(out, b.text);
            if indented {
                indent_argument(out, start, &mut self.formulas[first..]);
            } else if argument {
                out.push_str("\n}");
            }
        } else if b.kind == "align*" {
            let raw = b.original.trim();
            let result = self.catalog.alignment(raw, "align*");
            self.write_formula(
                out,
                math::Delimited {
                    raw,
                    inner: raw,
                    kind: "display",
                },
                result,
                "",
            );
        } else if let Some(result) = equation {
            self.write_formula(
                out,
                math::Delimited {
                    raw: b.original.trim(),
                    inner: b.text,
                    kind: "equation",
                },
                result,
                &id,
            );
        } else if b.kind == "paragraph" {
            self.inline(out, b.text);
        } else if b
            .original
            .trim_start()
            .strip_prefix(r"\begin")
            .and_then(|tail| scan::group(tail, '{', '}'))
            .is_some_and(|(n, _)| scan::literal_environment(n))
        {
            self.literal(out, b.original);
        } else {
            self.literal_with_math(out, b.original, "unsupported block");
        }
    }
}

// TeX displays can introduce several lines in the middle of a statement.
// Each mapped endpoint follows its line, including macro names inside a display.
fn indent_argument(out: &mut String, start: usize, formulas: &mut [Formula]) {
    let body = out.split_off(start);
    let mut from = start;
    let mut lines = Vec::new();
    let mut gap = false;
    let mut display = false;
    for line in body.split('\n') {
        // Inline rendering has folded TeX line ends to ordinary spaces.
        // Keep explicit non-breaking spaces and the gaps around displays.
        let text = line.trim_start_matches(' ');
        let begin = from + line.len() - text.len();
        from += line.len() + 1;
        if text.is_empty() {
            gap = true;
            continue;
        }
        if lines.is_empty() {
            out.push(':');
        } else if gap {
            out.push('\n');
        }
        gap = false;
        out.push_str("\n    ");
        if display && text != "$$" {
            out.push_str("    ");
        } else if text == "$$" || text.starts_with("$$:") {
            display = !display;
        }
        lines.push((begin, out.len()));
        out.push_str(text.trim_end_matches(' '));
    }
    if lines.is_empty() {
        // A comment-only argument still supplies one empty document.
        out.push_str("{}");
        return;
    }
    let position = |at| {
        let (before, after) = lines[lines.partition_point(|&(begin, _)| begin <= at) - 1];
        after + (at - before)
    };
    for formula in formulas {
        for span in
            std::iter::once(&mut formula.span).chain(formula.uses.iter_mut().map(|u| &mut u.span))
        {
            span.yu_start = position(span.yu_start);
            span.yu_end = position(span.yu_end);
        }
    }
}
