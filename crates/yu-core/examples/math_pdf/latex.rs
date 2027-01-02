//! Semantic markup from the evaluated manuscript, before pagination.
//! User strings enter through text escaping, label encoding, or checked
//! math, literal listings and panel readers. Never execute a TeX engine here.
mod algorithm;
mod article;
mod beamer;
mod callout;
mod external;
use article::{ArticlePage, Class};
mod display;
mod groups;
mod imported_diagram;
mod imported_table;
mod indent;
mod labels;
mod link_colors;
mod listing;
mod manual;
mod math;
mod panels;
mod structured;
mod text;
use self::text::{escape, key};
use super::bibliography::Entry;
use super::scene::{bookmarks, graphic::Dimensions, language};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    sync::Arc,
};
use yu_core::typeset::pdf::mixed::{
    English, SlideLine,
    book::{LineSettings, ParagraphPenalties},
};
type Tex = Result<String, String>;
pub(super) type Placed<'a> = (&'a str, &'a [SlideLine]);

// The class sets these registers at load time. Leave its original
// declarations in effect when the author chose the class defaults.
fn paragraph_penalties(out: &mut String, p: ParagraphPenalties, default: ParagraphPenalties) {
    for (name, value, initial) in [
        ("clubpenalty", p.club, default.club),
        ("widowpenalty", p.widow, default.widow),
        (
            "displaywidowpenalty",
            p.display_widow,
            default.display_widow,
        ),
    ] {
        if value != initial {
            writeln!(out, "\\{name}={value}").unwrap();
        }
    }
}

fn line_settings(out: &mut String, p: LineSettings) {
    let d = LineSettings::LATEX;
    for (name, value, default) in [
        ("pretolerance", p.pretolerance, d.pretolerance),
        ("tolerance", p.tolerance, d.tolerance),
        ("linepenalty", p.line, d.line),
        ("hyphenpenalty", p.hyphen, d.hyphen),
        ("exhyphenpenalty", p.explicit_hyphen, d.explicit_hyphen),
        ("relpenalty", p.relation, d.relation),
        ("binoppenalty", p.binary, d.binary),
        ("adjdemerits", p.adjacent, d.adjacent),
        ("doublehyphendemerits", p.double_hyphen, d.double_hyphen),
        ("finalhyphendemerits", p.final_hyphen, d.final_hyphen),
    ] {
        if value != default {
            writeln!(out, "\\{name}={value}").unwrap();
        }
    }
}

pub(super) fn export(input: &str) -> Tex {
    placed(input, &[])
}

pub(super) fn placed(input: &str, slides: &[Placed<'_>]) -> Tex {
    with_media(input, slides, Dimensions::new(), &[])
}

pub(super) fn with_media(
    input: &str,
    slides: &[Placed<'_>],
    media: Dimensions,
    displays: &[(&str, Option<f32>)],
) -> Tex {
    with_labels(input, slides, media, displays, &[], &[])
}

pub(super) fn with_labels(
    input: &str,
    slides: &[Placed<'_>],
    media: Dimensions,
    displays: &[(&str, Option<f32>)],
    labels: &[(String, String)],
    aliases: &[(String, String)],
) -> Tex {
    let mut spans = parse(input)?;
    let links = link_colors::take(&mut spans)?;
    listing::prepare(&mut spans);
    if !slides.is_empty() {
        // A fresh export may select a different document branch. Never
        // move coordinates onto paragraphs with a different layout tag.
        for frame in spans.split_mut(|s| s.kind == "slide-end") {
            let spec = frame
                .iter()
                .find(|s| {
                    s.kind == "statement-end"
                        && s.family == "layout"
                        && s.name.starts_with("beamer-v1 ")
                })
                .map(|s| s.name);
            if let Some(tag) = spec {
                for part in frame
                    .iter_mut()
                    .filter(|s| matches!(s.kind, "paragraph" | "display"))
                {
                    part.stock = Some(tag);
                }
            }
        }
        let tags = spans.iter().filter_map(Span::slide_tag);
        if tags.eq(slides.iter().map(|p| p.0)) {
            for (span, (_, lines)) in spans
                .iter_mut()
                .filter(|s| s.slide_tag().is_some())
                .zip(slides)
            {
                span.lines = lines;
            }
        }
    }
    let mut paper = Paper {
        media,
        ..Default::default()
    };
    paper.index.source_keys = labels::keys(labels, aliases);
    let mut layout = assemble_output(&mut paper, &mut spans, displays)?;
    // The author may have added labels since migration. Only the actual
    // document branch knows all destinations, including individual math
    // rows. On collision rebuild the TeX body once without those aliases.
    if let Some(keys) = paper.index.without_conflicts() {
        paper = Paper {
            media: paper.media,
            ..Default::default()
        };
        paper.index.source_keys = keys;
        layout = assemble_output(&mut paper, &mut spans, displays)?;
    }
    paper.finish(layout, links)
}

fn assemble_output(
    paper: &mut Paper,
    spans: &mut [Span<'_>],
    displays: &[(&str, Option<f32>)],
) -> Result<Option<beamer::Layout>, String> {
    if spans.iter().any(|s| s.kind == "slide-start") {
        let (mut layout, body) = match &*spans {
            [head, rest @ ..] if head.kind == "slide-format" => {
                (beamer::Layout::read(&head.text)?, rest)
            }
            rest => (beamer::Layout::SLIDES, rest),
        };
        layout.select_math(body);
        layout.frame_style(body)?;
        beamer::assemble(paper, body, layout)?;
        Ok(Some(layout))
    } else {
        if let [head, rest @ ..] = &*spans
            && head.kind == "article-grid"
        {
            let grid = article::grid(&head.text)?;
            paper.structure.document_equations = head.family == "document";
            let base = grid.0;
            paper.grid = Some(grid);
            // The LaTeX run may choose a different document branch.
            // Only reuse the measurements for the identical sequence
            // of alignment tables, including all tags and labels.
            let aligned = |p: &Span| p.kind == "display" && p.text.starts_with("<mtable");
            if !displays.is_empty()
                && rest
                    .iter()
                    .filter(|p| aligned(p))
                    .map(|p| p.text.as_str())
                    .eq(displays.iter().map(|(text, _)| *text))
            {
                for (span, (_, size)) in spans[1..].iter_mut().filter(|p| aligned(p)).zip(displays)
                {
                    let desired = span.article_size.unwrap_or(base);
                    if let Some(pt) = size
                        && *pt + 0.1 < f32::from(desired)
                        && span.points.is_none()
                    {
                        span.article_size = Some(((*pt + 0.1).floor() as u8).max(5));
                    }
                }
            }
            paper.assemble(&spans[1..])?;
        } else {
            paper.assemble(spans)?;
        }
        Ok(None)
    }
}

#[derive(Clone)]
struct Span<'a> {
    kind: &'a str,
    lines: &'a [SlideLine],
    stock: Option<&'a str>,
    slide_style: Option<(usize, [u8; 3])>,
    slide_size: Option<u16>,
    article_size: Option<u8>,
    article_ink: Option<[u8; 3]>,
    points: Option<yu_core::typeset::pdf::mixed::FontPoints>,
    family: &'a str,
    level: usize,
    name: &'a str,
    text: String,
    english: Option<Arc<English>>,
}
impl<'a> Span<'a> {
    // The class paints the heading and proof mark itself. Put the
    // color declaration outside the environment so it covers both.
    fn statement_color(&self, body: &mut String) {
        if let Some([r, g, b]) = self.article_ink {
            write!(body, "\n\\begingroup\\color[RGB]{{{r},{g},{b}}}").unwrap();
        }
    }

    fn colored(&self, body: String, index: &Index) -> String {
        if let Some([r, g, b]) = self.article_ink {
            // \textcolor enters horizontal mode before the first glyph.
            // Let jsclasses see an opening bracket at the paragraph
            // boundary so it can remove the leading half-width bearing.
            if index.metrics.is_some_and(|m| m.native_mag.is_some())
                && body.starts_with(['（', '「', '『', '【', '〈', '《', '［'])
            {
                format!(r"{{\color[RGB]{{{r},{g},{b}}}{body}}}")
            } else {
                format!(r"\textcolor[RGB]{{{r},{g},{b}}}{{{body}}}")
            }
        } else {
            body
        }
    }
    fn slide_tag(&self) -> Option<&'a str> {
        if self.family == "layout"
            && matches!(self.kind, "paragraph" | "display" | "drawing" | "graphic")
        {
            self.name.strip_prefix("slide-v1 ")
        } else {
            self.stock
        }
    }
}
fn parse(input: &str) -> Result<Vec<Span<'_>>, String> {
    let mut lines = input.lines().peekable();
    let mut result: Vec<Span<'_>> = vec![];
    let mut languages = language::Languages::default();
    let mut slide_size = None;
    let mut slide_style = None;
    let mut frame_title = false;
    let mut article_size = None;
    let mut article_ink = None;
    let mut point_fonts = super::scene::FontSizes::default();
    let mut front_size = None;
    let mut rules = 0usize;
    while let Some(line) = lines.next() {
        let mut fields = line.splitn(3, ' ');
        let kind = fields.next().unwrap();
        let level = fields
            .next()
            .and_then(|n| n.parse().ok())
            .ok_or("missing span level")?;
        let family = fields.next().ok_or("missing span family")?;
        let name = lines.next().ok_or("missing span name")?;
        let mut text = lines
            .next()
            .and_then(|x| x.strip_prefix('|'))
            .ok_or("missing span text")?
            .to_owned();
        while let Some(more) = lines.next_if(|x| x.starts_with('|')) {
            text.push('\n');
            text.push_str(&more[1..]);
        }
        match kind {
            "inline-rule" if name == "end" => {
                rules = rules.checked_sub(1).ok_or("unmatched inline rule")?;
                // Keep a single emphasized word in the surrounding ink run.
                // A color pop inside \emph hides its last glyph from \/ and
                // a new \textcolor would eat the space after the word.
                if let [.., open, body] = result.as_slice()
                    && open.kind == "inline-rule"
                    && open.name == "emph"
                    && body.kind == "text"
                    && body.family.is_empty()
                    && body.article_ink.is_some()
                    && body.points.is_none()
                    && body.article_size.is_none()
                {
                    let mut word = result.pop().unwrap();
                    word.family = "tex-emph";
                    *result.last_mut().unwrap() = word;
                    continue;
                }
            }
            "inline-rule" if rules < 64 => rules += 1,
            "inline-rule" => return Err("too many nested inline rules".into()),
            "paragraph" | "display" | "slide-end" if rules > 0 => {
                return Err("inline rule crosses a paragraph".into());
            }
            "slide-start" => frame_title = true,
            "slide-title-end" => frame_title = false,
            _ => {}
        }
        if kind == "font-size" {
            point_fonts.start(&text)?;
        } else if kind == "end-font-size" {
            point_fonts.end()?;
        } else if kind == "slide-size" {
            slide_size = Some(text.parse().map_err(|_| "invalid slide text size")?);
        } else if kind == "slide-style" || kind == "article-ink" {
            let mut parts = text.split_whitespace();
            let mut channel = || {
                parts
                    .next()
                    .and_then(|c| c.parse::<u8>().ok())
                    .ok_or("invalid slide ink")
            };
            let color = [channel()?, channel()?, channel()?];
            if parts.next().is_some() {
                return Err("invalid slide ink".into());
            }
            if kind == "slide-style" {
                slide_style = Some((level, color));
            } else {
                article_ink = Some(color);
            }
        } else if kind == "article-size" {
            article_size = Some(
                text.parse()
                    .ok()
                    .filter(|n| (5..=48).contains(n))
                    .ok_or("invalid article text size")?,
            );
        } else if kind == "language-start" {
            languages.push(&text)?;
        } else if kind == "language-end" {
            languages.pop()?;
        } else if kind == "statement-end" && family == "heading-option" {
            // A rich theorem/proof title replaces the standard prefix.
            // Its content follows this non-printing marker inside the block.
            continue;
        } else if !matches!(
            kind,
            "keep" | "enter" | "leave" | "columns" | "column-separator" | "runin-separator"
        ) && (kind != "paper" || family == "layout" && name.starts_with("js-v1 "))
        {
            if kind == "paragraph" {
                front_size = if family == "layout" && text == "front" {
                    article::front_size(name)?
                } else {
                    None
                };
            }
            result.push(Span {
                kind,
                lines: &[],
                stock: None,
                // The frame heading is painted by its theme. Keep its text
                // free of the default Yumark title weight, color and PDF metadata.
                slide_style: slide_style.take().filter(|_| !frame_title),
                slide_size: slide_size.take(),
                points: point_fonts.current(),
                article_ink: article_ink.take(),
                article_size: article_size.take().map(|n| front_size.unwrap_or(n)),
                level,
                family: if frame_title && family == "tex-strong" {
                    ""
                } else {
                    family
                },
                name,
                text,
                english: languages.current().cloned(),
            });
        }
    }
    if rules != 0 {
        return Err("unclosed inline rule".into());
    }
    point_fonts.finish()?;
    languages.finish()?;
    Ok(result)
}

#[derive(Clone, Default)]
struct Index {
    metrics: Option<article::Metrics>,
    heading: bool,
    ams_quote: bool,
    t1_literal: bool,
    external: external::Records,
    listings: Vec<String>,
    listing_names: listing::Names,
    class_front: bool,
    beamer: bool,
    labels: BTreeMap<String, (String, String)>,
    named_claims: BTreeSet<String>,
    source_keys: Arc<labels::Keys>,
    names: super::scene::references::names::Names,
    clever: bool,
    references: Vec<(String, String)>,
    books: BTreeMap<String, Result<Entry, String>>,
    work_order: Vec<String>,
    sort: BTreeMap<String, String>,
    citations: Vec<String>,
    cited: BTreeSet<String>,
    manual: BTreeSet<String>,
    beamer_bib: BTreeSet<String>,
    beamer_cites: Option<manual::Style>,
    document_captions: BTreeSet<&'static str>,
    section_captions: BTreeSet<&'static str>,
    table_array: bool,
    caption_package: bool,
    here_float: bool,
}
impl Index {
    fn label(&mut self, name: &str, family: &str, title: &str) -> Tex {
        if name.is_empty() {
            return Ok(String::new());
        }
        if self
            .labels
            .insert(name.into(), (family.into(), title.trim().into()))
            .is_some()
        {
            return Err(format!("duplicate label {name:?}"));
        }
        Ok(self.label_commands(name, family))
    }
    fn reference(&mut self, s: &Span) -> Tex {
        if s.kind == "auto-ref" && matches!(s.family, "Cref" | "cref") {
            let mut ids = Vec::new();
            for name in super::scene::references::names::keys(&s.text) {
                let name = name?;
                self.references.push((name.into(), String::new()));
                ids.push(self.label_key(name));
            }
            self.clever = true;
            return Ok(format!(r"\{}{{{}}}", s.family, ids.join(",")));
        }
        let (name, family) = if s.kind == "auto-ref" {
            (s.text.as_str(), "")
        } else if s.kind == "page" && s.family == "page-number" {
            // Suppressing the link does not restrict the target's counter.
            (s.name, "")
        } else {
            (s.name, s.family)
        };
        if name.is_empty() {
            return Err("empty reference".into());
        }
        let i = self.references.len();
        self.references.push((name.into(), family.into()));
        let id = self.label_key(name);
        Ok(match (s.kind, family) {
            // In migrated TeX the author supplies any surrounding words.
            ("auto-ref", _) if s.family == "tex-number" => format!(r"\ref{{{id}}}"),
            ("auto-ref", _) if s.family == "tex-plain-number" => format!(r"\ref*{{{id}}}"),
            ("auto-ref", _) if s.family == "tex-paren" => format!(r"\eqref{{{id}}}"),
            ("page", _) if s.family == "page-number" => format!(r"\pageref*{{{id}}}"),
            // Beamer's \pageref prints the page but does not link it.
            // Keep a single link to the same anchor in every frame layout.
            ("page", _) if self.beamer => format!(r"\hyperref[{id}]{{\pageref*{{{id}}}}}"),
            ("page", _) => format!(r"\pageref{{{id}}}"),
            ("prefix-ref", "equation") => format!(r"{}\eqref{{{id}}}", escape(&s.text)?),
            (_, "equation") => format!(r"\eqref{{{id}}}"),
            _ => format!("\0{i}\0"),
        })
    }
    fn cite(&mut self, name: &str) {
        if self.cited.insert(name.to_owned()) {
            self.citations.push(name.to_owned());
        }
    }
    fn bibliography(&self) -> Tex {
        let mut out = String::new();
        let mut selected: Vec<_> = self.citations.iter().collect();
        if let Some(at) = selected.iter().position(|k| k.as_str() == "*") {
            let mut seen: BTreeSet<_> = selected[..at].iter().copied().collect();
            let later = selected.split_off(at);
            selected.extend(
                self.work_order
                    .iter()
                    .chain(later.into_iter().skip(1))
                    .filter(|k| seen.insert(*k)),
            );
        }
        if !self.sort.is_empty() {
            selected.sort_by_key(|k| self.sort.get(*k));
        }
        if !selected.is_empty() {
            writeln!(out, "\n\\begin{{thebibliography}}{{{}}}", selected.len()).unwrap();
            let mut previous = None;
            for k in selected {
                let text = self
                    .books
                    .get(k)
                    .ok_or_else(|| format!("unknown bibliography key {k:?}"))?;
                let entry = text.as_ref().map_err(Clone::clone)?;
                write!(out, "\\bibitem{{{}}} ", key(k)).unwrap();
                entry.write(&mut out, &mut previous, r"\bysame");
                out.push('\n');
            }
            out.push_str("\\end{thebibliography}\n");
        }
        Ok(out)
    }
    fn resolve(&self, source: &str, ja: bool) -> Tex {
        let refs = self
            .references
            .iter()
            .map(|(name, want)| {
                if let Some(cmd) = want.strip_prefix("tex-external-") {
                    return self.external_command(name, cmd);
                }
                if let Some(cmd @ ("ref" | "eqref" | "pageref" | "autoref")) =
                    want.strip_prefix("tex-missing-")
                {
                    // An original key can collide with a synthesized
                    // texrefN. The disjoint prefix cannot be a real key.
                    let mut id = text::label_key(name);
                    if self.labels.contains_key(name) {
                        id.insert_str(0, "yu:pending:");
                    }
                    return Ok(format!(r"\{cmd}{{{id}}}"));
                }
                let (family, title) = self
                    .labels
                    .get(name)
                    .ok_or_else(|| format!("unknown label {name:?}"))?;
                if !want.is_empty() && family != want {
                    return Err(format!("expected {want} for {name:?}, got {family}"));
                }
                if family == "tex-bib" && self.manual.contains(name) {
                    if self.beamer_bib.contains(name) {
                        return Ok(format!(
                            r"\hyperlink{{beamerbib{}}}{{{}}}",
                            manual::id(name),
                            escape(title)?
                        ));
                    }
                    // A bare bibref is a label without the brackets of \cite.
                    return Ok(format!(
                        r"\hyperlink{{cite.{}}}{{{}}}",
                        manual::id(name),
                        escape(title)?
                    ));
                }
                if matches!(family.as_str(), "tex-bib" | "texpoint") {
                    return Ok(format!(
                        r"\hyperref[{}]{{{}}}",
                        self.label_key(name),
                        escape(title)?
                    ));
                }
                if want.is_empty() && self.named_claims.contains(name) {
                    // Several names can share the same claim counter.
                    // Keep hyperref's tied space and terminating \null,
                    // but take the name from this individual destination.
                    let id = self.label_key(name);
                    return Ok(format!(
                        r"\hyperref[{id}]{{{}~\ref*{{{id}}}\null}}",
                        escape(title)?
                    ));
                }
                let prefix = match (family.as_str(), ja) {
                    ("equation", false) => "",
                    ("equation", true) => "式",
                    ("section", false) => "Section",
                    ("chapter", false) => "Chapter",
                    ("part", false) => "Part",
                    ("section" | "chapter" | "part", true) => "第",
                    ("figure", false) => "Figure",
                    ("figure", true) => "図",
                    ("table", false) => "Table",
                    ("table", true) => "表",
                    _ => title.as_str(),
                };
                let suffix = match (family.as_str(), ja) {
                    ("section", true) => "節",
                    ("chapter", true) => "章",
                    ("part", true) => "部",
                    _ => "",
                };
                let cmd = if family == "equation" { "eqref" } else { "ref" };
                let gap = if prefix.ends_with(|c: char| c.is_ascii_alphanumeric()) {
                    "~"
                } else {
                    ""
                };
                Ok(format!(
                    "{}{gap}\\{cmd}{{{}}}{suffix}",
                    escape(prefix)?,
                    self.label_key(name)
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        // NUL never occurs in escaped input. Resolve forward references
        // once, after all names have been registered.
        let resolve = |key: &str| -> Tex {
            if let Some(pair) = key.strip_prefix("math:") {
                let (cmd @ ("ref" | "ref*" | "eqref" | "label"), name) =
                    pair.split_once(':').ok_or("invalid math reference")?
                else {
                    return Err("invalid math reference".into());
                };
                if !self.labels.contains_key(name) {
                    return Err(format!("unknown label {name:?}"));
                }
                return Ok(if cmd == "label" {
                    self.label_key(name)
                } else {
                    format!("\\{cmd}{{{}}}", self.label_key(name))
                });
            }
            key.parse::<usize>()
                .ok()
                .and_then(|j| refs.get(j))
                .cloned()
                .ok_or_else(|| "invalid reference".into())
        };
        let mut out = String::new();
        for (i, part) in source.split('\0').enumerate() {
            if i % 2 == 0 {
                out.push_str(part)
            } else if let Some(id) = part.strip_prefix("listing:") {
                let listing = id
                    .parse::<usize>()
                    .ok()
                    .and_then(|i| self.listings.get(i))
                    .ok_or("invalid listing")?;
                // A caption can include a forward reference. The literal
                // program has already been checked to contain no NUL bytes.
                for (i, s) in listing.split('\0').enumerate() {
                    if i % 2 == 0 {
                        out.push_str(s)
                    } else {
                        out.push_str(&resolve(s)?)
                    }
                }
            } else {
                out.push_str(&resolve(part)?)
            }
        }
        Ok(out)
    }
}

// These arguments may be closed and reopened at an actual line break.
// Frames and width-constrained boxes instead have to stay in one piece.
fn text_rule(name: &str) -> Option<&'static str> {
    Some(match name {
        "emph" => r"\emph{",
        "strong" => r"\textbf{",
        "italic" => r"\textit{",
        "upright" => r"\textup{",
        "sans" => r"\textsf{",
        "normal" => r"\textnormal{",
        "under" => r"\uline{",
        "double" => r"\uuline{",
        "wave" => r"\uwave{",
        "strike" => r"\sout{",
        _ => return None,
    })
}

fn text_style(family: &str, body: String) -> String {
    match family {
        "tex-italic" => format!(r"\textit{{{body}}}"),
        "tex-emph" => format!(r"\emph{{{body}}}"),
        "tex-emph-corrected" => format!(r"{{\em {body}\/}}"),
        "tex-strong" => format!(r"\textbf{{{body}}}"),
        "tex-sans" => format!(r"\textsf{{{body}}}"),
        _ => body,
    }
}

fn inline(s: &Span, index: &mut Index) -> Result<Option<String>, String> {
    if s.kind == "inline-rule" {
        if let Some((name @ ("fill" | "fill-strut"), value)) = s.name.split_once(' ') {
            let mut parts = value.split_ascii_whitespace();
            let mut channel = || {
                parts
                    .next()
                    .and_then(|c| c.parse::<u8>().ok())
                    .ok_or("invalid box color")
            };
            let (r, g, b) = (channel()?, channel()?, channel()?);
            if parts.next().is_some() {
                return Err("invalid box color".into());
            }
            let strut = if name == "fill-strut" { r"\strut " } else { "" };
            return Ok(Some(format!(r"\colorbox[RGB]{{{r},{g},{b}}}{{{strut}")));
        }
        if let Some(tag) = s.name.strip_prefix("box ") {
            use yu_core::typeset::pdf::mixed::text_box::{Side, Spec, Unit};
            let spec = Spec::parse(tag)?;
            let unit = match spec.unit {
                Unit::Bp => "bp",
                Unit::Em => "em",
                Unit::Line => r"\linewidth",
            };
            let side = match spec.side {
                Side::Left => "[l]",
                Side::Center => "",
                Side::Right => "[r]",
                Side::Spread => "[s]",
            };
            return Ok(Some(format!(r"\makebox[{}{unit}]{side}{{", spec.width)));
        }
        return Ok(Some(
            match s.name {
                "frame" => r"\fbox{",
                "end" => "}",
                name => text_rule(name).ok_or("unknown inline rule")?,
            }
            .into(),
        ));
    }
    let mut part = inline_body(s, index)?;
    if let (Some((_, [r, g, b])), Some(tex)) = (s.slide_style, &mut part)
        && [r, g, b] != [0; 3]
        && !tex.trim().is_empty()
    {
        *tex = format!(r"{{\color[RGB]{{{r},{g},{b}}}{tex}}}");
    }
    Ok(part)
}

fn inline_body(s: &Span, index: &mut Index) -> Result<Option<String>, String> {
    inline_fragment(s, index, false)
}

fn inline_fragment(
    s: &Span,
    index: &mut Index,
    split_address: bool,
) -> Result<Option<String>, String> {
    let data = &s.text;
    let body = match s.kind {
        "line-break" if data.is_empty() => "\\newline\n".into(),
        "line-break" => super::scene::line_gap::latex(data).ok_or("invalid line gap")?,
        "text" if s.family == "beamer-title" => r"\insertframetitle".into(),
        // The opening brace stops \ignorespaces after a display before
        // TeX expands \space. A trailing {} alone would lose that glue.
        "text" if s.family == "word-space" && data == "\u{a0}" => r"{\space}".into(),
        "text" if s.family == "section-sign" && data == "§" => r"\S{}".into(),
        "text" if s.family == "ja-dash" && data == "–" => "–".into(),
        "text" if s.family == "ja-fraction" && matches!(data.as_str(), "¼" | "½" | "¾") => {
            data.into()
        }
        "text" if matches!(s.family, "tex-external-ref" | "tex-external-pageref") => {
            index.external_value(s)?
        }
        "text" if s.family.starts_with("tex-missing-") => {
            if s.name.is_empty()
                || !matches!(
                    s.family,
                    "tex-missing-ref"
                        | "tex-missing-eqref"
                        | "tex-missing-pageref"
                        | "tex-missing-autoref"
                )
            {
                return Err("invalid unresolved reference".into());
            }
            let i = index.references.len();
            index.references.push((s.name.into(), s.family.into()));
            format!("\0{i}\0")
        }
        "text" if s.family == "badge" => {
            let (shape, color) = s.name.split_once(' ').ok_or("invalid badge")?;
            let cmd = match shape {
                "disc" => "fill",
                "ring" => "draw",
                _ => return Err("unknown badge style".into()),
            };
            let rgb: Vec<_> = color
                .split_ascii_whitespace()
                .map(str::parse::<u8>)
                .collect::<Result<_, _>>()
                .map_err(|_| "invalid badge color")?;
            let [r, g, b] = rgb.as_slice() else {
                return Err("invalid badge color".into());
            };
            let label = escape(data)?;
            format!(
                r"\tikz[baseline=(mark.base)]\node[circle,inner sep=1pt,minimum size=8.2bp,{cmd}={{rgb,255:red,{r};green,{g};blue,{b}}},font=\fontsize{{6}}{{6}}\selectfont\bfseries](mark){{{label}}};"
            )
        }
        // \nolinkurl builds a math list. In a heading that changes
        // the depth before the next paragraph or longtable. Short sized
        // identifiers stay in typewriter text. Long paths and names
        // containing underscores still need the normal code breakpoints.
        // A URL split at a measured line boundary still points to the
        // complete address. Only the label is a typewriter fragment.
        "text" if split_address => text::typewriter(data)?,
        "text" if s.family == "typewriter" => text::fixed_typewriter(data)?,
        // A quoted line of typewriter text has the same pitch and
        // advances as \ttfamily, including punctuation in a file name.
        // OT1 \_ builds a narrow rule instead of a full-width character.
        "text" if s.family == "literal" && index.ams_quote => {
            index.t1_literal |= data.contains('_');
            text::typewriter(data)?
        }
        "text"
            if s.family == "literal"
                && (index.heading || (s.article_size.is_some() && !data.contains(['/', '_']))) =>
        {
            text::typewriter(data)?
        }
        "text" if s.family == "literal" => text::code(data)?,
        "text" => language::encode(
            data,
            s.english.as_deref(),
            |word| match index.metrics {
                Some(m) => m.escape(word),
                None if index.heading => text::heading(word),
                None => escape(word),
            },
            r"\-",
            |word, keep| {
                if keep {
                    format!(r"\mbox{{{word}}}")
                } else {
                    word
                }
            },
        )?,
        "inline" if index.heading => math::heading(data)?,
        "inline" => format!("$ {} $", math::formula(data)?),
        "glue" if data == "newblock" => r"\newblock ".into(),
        "glue" if data.starts_with("after-line ") => {
            let n = super::scene::after_line(data).ok_or("invalid line skip")?;
            format!(r"\vadjust{{\vskip {:.3}bp}}", f64::from(n) / 1000.)
        }
        "glue" if data.starts_with("rule ") => super::scene::rule::Rule::read(data)
            .ok_or("invalid inline rule")?
            .tex(),
        "glue" if data.ends_with(" keep dots") => r"\dotfill{}".into(),
        "glue" if data.ends_with(" keep rule") => r"\hrulefill{}".into(),
        "glue" if data == "0 0 0 1 0 0 1" => r"\allowbreak{}".into(),
        "glue" if data == "167 0 0 1 0 0 1" => r"\,".into(),
        "glue" if data == "222 0 0 1 0 0 1" => r"\:".into(),
        "glue" if data == "278 0 0 1 0 0 1" => r"\;".into(),
        "glue" if data == "500 0 0 1 0 0 1" => r"\enspace ".into(),
        "glue" if data == "1000 0 0 1 0 0 1" => r"\quad ".into(),
        "glue" if data == "2000 0 0 1 0 0 1" => r"\qquad ".into(),
        "glue" if index.heading && data == "0 * 1 1 0 0 1" => {
            r"\texorpdfstring{\hfill{}}{ }".into()
        }
        "glue" => {
            let mut x = data.split_whitespace();
            let natural = x
                .next()
                .and_then(|n| n.parse::<u32>().ok())
                .ok_or("invalid glue")?;
            let fill = if x.next() == Some("*") {
                r"\hfill{}"
            } else {
                ""
            };
            format!("\\hspace{{{}em}}{fill}", f64::from(natural) / 1000.)
        }
        "bottom" => {
            let note = data.splitn(3, ' ').nth(2).ok_or("invalid footnote")?;
            format!(r"\footnote{{{}}}", escape(note)?)
        }
        "auto-ref" | "page" | "ref" | "prefix-ref" => index.reference(s)?,
        "caption" if matches!(s.family, "tex-bib" | "texpoint") => {
            let label = index.label(s.name, s.family, data)?;
            let shown = if s.family == "texpoint" {
                ""
            } else {
                data.as_str()
            };
            format!(r"\phantomsection{label}{}", escape(shown)?)
        }
        "citation" => {
            let (name, note) = match data.split_once('\t') {
                Some((name, note)) => (name, cite_option(escape(note)?)),
                None => (data.as_str(), String::new()),
            };
            index.cite(name);
            format!(r"\cite{note}{{{}}}", key(name))
        }
        "defer" => return Err("defer needs page layout and cannot be exported to LaTeX".into()),
        _ => return Ok(None),
    };
    let body = match (s.kind, s.family) {
        ("text" | "inline", "web-url") => {
            if !yu_core::typeset::pdf::mixed::web_address(s.name) {
                return Err("invalid hyperlink URI".into());
            }
            let uri = s
                .name
                .replace('%', r"\%")
                .replace('#', r"\#")
                .replace('&', r"\&");
            if s.kind == "text" && s.name == data {
                // Keep the verbatim URL breakpoints used by hyperref.
                format!(r"\url{{{uri}}}")
            } else {
                format!(r"\href{{{uri}}}{{{body}}}")
            }
        }
        ("text" | "inline", "text-link") => {
            format!(r"\hyperref[{}]{{{body}}}", index.label_key(s.name))
        }
        ("auto-ref", "tex-plain-number") if !s.name.is_empty() => {
            format!(r"\hyperref[{}]{{{body}}}", index.label_key(s.name))
        }
        ("text" | "inline", family) => text_style(family, body),
        _ => body,
    };
    let body = s.colored(body, index);
    if let Some(explicit) = s.points {
        let factor = index
            .metrics
            .filter(|m| m.jsclasses())
            .map_or(1., |m| m.font(10).0 * 72.27 / 720.);
        let size = explicit.size * factor;
        let pitch = if explicit.leading > 0. {
            format!("{:.5}pt", explicit.leading * factor)
        } else {
            r"\baselineskip".to_owned()
        };
        return Ok(Some(format!(
            r"{{\fontsize{{{size:.5}pt}}{{{pitch}}}\selectfont {body}}}"
        )));
    }
    if let (Some(n), Some(metrics)) = (s.article_size, index.metrics) {
        if index.class_front || named_size(s, index).is_some() {
            return Ok(Some(body));
        }
        let (size, pitch) = metrics.font(n);
        return Ok(Some(format!(
            r"{{\linespread{{1}}\fontsize{{{size:.5}bp}}{{{pitch:.5}bp}}\selectfont {body}}}"
        )));
    }
    Ok(Some(body))
}

// latex.ltx scans a citation's optional argument twice. The first
// scan (\@citex@checkblank) strips an outer group before forwarding
// to \@citex. Preserve a group for the second scan, even when the
// bracket belongs to a command such as \textcolor[RGB].
fn cite_option(note: String) -> String {
    if note.contains(']') {
        format!("[{{{{{note}}}}}]")
    } else {
        format!("[{note}]")
    }
}

fn named_size(s: &Span, index: &Index) -> Option<&'static str> {
    if !(matches!(s.kind, "text" | "inline" | "page")
        || s.kind == "line-break" && !s.text.is_empty()
        || s.kind == "auto-ref" && s.family == "tex-plain-number")
        || s.points.is_some()
        || index.class_front
        || index.metrics.is_some_and(|m| m.native_mag.is_none())
    {
        return None;
    }
    article::size_command(s.article_size?)
}

// Keep one class declaration for adjacent text, code and inline math.
// End the group at a style boundary, link marker or paragraph. A TeX
// control word eats a leading space, so delimit it before that space.
fn inline_run(
    first: &Span,
    tail: &mut &[Span],
    index: &mut Index,
    slide: Option<(u16, u16)>,
) -> Result<Option<String>, String> {
    if first.kind == "citation" && first.family == "citation-note" {
        let end = tail
            .iter()
            .position(|s| matches!(s.family, "citation-note" | "citation-end"))
            .ok_or("expected end of citation note")?;
        if tail[end].family != "citation-end" {
            return Err("nested citation note".into());
        }
        let mut body = &tail[..end];
        index.cite(&first.text);
        let note = take_text(&mut body, index)?;
        if !body.is_empty() {
            return Err("expected inline citation note".into());
        }
        *tail = &tail[end + 1..];
        return Ok(Some(format!(
            r"\cite{}{{{}}}",
            cite_option(note),
            key(&first.text)
        )));
    }
    // \hyperref[sec:proof]{Lemma \ref*{lem:key} and $x$} has one
    // destination. Keep the unlinked number and the formula inside
    // the original caption. A later ordinary \ref owns its own link.
    let same = |s: &Span| {
        s.name == first.name
            && matches!(
                (s.kind, s.family),
                ("text" | "inline", "text-link") | ("auto-ref", "tex-plain-number")
            )
    };
    if !first.name.is_empty() && same(first) && tail.first().is_some_and(same) {
        let n = tail.iter().take_while(|s| same(s)).count();
        let parts = std::iter::once(first)
            .chain(&tail[..n])
            .map(|s| Span {
                family: if s.kind == "auto-ref" { s.family } else { "" },
                name: "",
                ..s.clone()
            })
            .collect::<Vec<_>>();
        let mut remaining = parts.as_slice();
        let caption = if let Some((size, base)) = slide {
            beamer::paragraph_text(&mut remaining, index, size, base)?
        } else {
            take_text(&mut remaining, index)?
        };
        if !remaining.is_empty() {
            return Err("unexpected span in internal link".into());
        }
        *tail = &tail[n..];
        return Ok(Some(format!(
            r"\hyperref[{}]{{{caption}}}",
            index.label_key(first.name)
        )));
    }
    if first.kind == "footnote-start" {
        let mark = if first.text.is_empty() {
            String::new()
        } else {
            let n = first
                .text
                .parse::<u32>()
                .ok()
                .filter(|n| *n > 0)
                .ok_or("invalid footnote number")?;
            format!("[{n}]")
        };
        let end = tail
            .iter()
            .position(|s| matches!(s.kind, "footnote-start" | "footnote-end"))
            .ok_or("unclosed footnote")?;
        if tail[end].kind != "footnote-end" {
            return Err("nested footnote".into());
        }
        let mut body = &tail[..end];
        let text = take_text(&mut body, index)?;
        if !body.is_empty() {
            return Err("expected inline footnote text".into());
        }
        *tail = &tail[end + 1..];
        return Ok(Some(format!(r"\footnote{mark}{{{text}}}")));
    }
    // A text color can cover prose and several formulas. Each
    // \textcolor also inserts whatsits into the horizontal list.
    // A complete cleveref command owns its links. Keep separate
    // link captions, raw reference markers and boxes intact.
    let same_ink = |s: &Span| {
        matches!(
            (s.kind, s.family),
            (
                "text" | "inline",
                "" | "tex-italic" | "tex-strong" | "tex-emph" | "tex-sans"
            ) | ("auto-ref", "cref" | "Cref")
        ) && s.points.is_none()
            && s.article_size.is_none()
            && s.slide_style.is_none()
            && s.article_ink == first.article_ink
    };
    // The marks borrow the color of the brackets. Strip it once
    // around the complete group so that \cite still owns its keys
    // and \textcolor cannot swallow the space following the group.
    if first.article_ink.is_some() && same_ink(first) && !index.manual.is_empty() {
        let key = |s: &Span| s.kind == "ref" && s.family == "tex-bib";
        let n = tail.iter().take_while(|s| same_ink(s) || key(s)).count();
        if let Some(last) = tail[..n].iter().rposition(key)
            && tail[last + 1..n]
                .iter()
                .any(|s| s.kind == "text" && s.text == "]")
        {
            let plain: Vec<_> = std::iter::once(first)
                .chain(&tail[..n])
                .map(|s| Span {
                    article_ink: None,
                    ..s.clone()
                })
                .collect();
            let mut body = plain.as_slice();
            let text = take_text(&mut body, index)?;
            if !body.is_empty() {
                return Err("expected inline citation text".into());
            }
            *tail = &tail[n..];
            return Ok(Some(first.colored(text, index)));
        }
    }
    if let Some(part) = manual::List::citation(first, tail, index)? {
        return Ok(Some(first.colored(part, index)));
    }
    if let Some(part) = manual::slide_citation(first, tail, index)? {
        return Ok(Some(part));
    }
    let name = named_size(first, index);
    let n = if name.is_some() {
        tail.iter()
            .take_while(|s| named_size(s, index) == name)
            .count()
    } else {
        // Do not consume the opening bracket of a more complex locator.
        let same_ink = |s: &Span| {
            same_ink(s) && !(s.kind == "text" && s.text == "[" && !index.manual.is_empty())
        };
        if first.article_ink.is_none() || !same_ink(first) || !tail.first().is_some_and(same_ink) {
            return inline(first, index);
        }
        tail.iter().take_while(|s| same_ink(s)).count()
    };
    let (rest, after) = tail.split_at(n);
    *tail = after;
    // The prefix and number of a page reference commonly share both
    // declarations. Put the color outside the run when it is uniform.
    let uniform = first.article_ink.is_some()
        && n > 0
        && rest.iter().all(|s| s.article_ink == first.article_ink);
    let mut text = String::new();
    for s in std::iter::once(first).chain(rest) {
        let plain;
        let part = if uniform {
            plain = Span {
                article_ink: None,
                ..s.clone()
            };
            &plain
        } else {
            s
        };
        text.push_str(&inline(part, index)?.ok_or("missing inline text")?);
    }
    if uniform {
        text = first.colored(text, index);
    }
    let Some(name) = name else {
        return Ok(Some(text));
    };
    let gap = if text.starts_with(char::is_whitespace) {
        "{}"
    } else {
        " "
    };
    Ok(Some(format!(r"{{\{name}{gap}{text}}}")))
}

fn japanese_letter(c: char) -> bool {
    matches!(c, '々' | '〇' | '〆' | 'ぁ'..='ゖ' | 'ァ'..='ヺ' | 'ー' | '\u{3400}'..='\u{9fff}')
}

fn push_inline(out: &mut String, s: &Span, next: &[Span], part: &str, index: &Index) {
    // A digit closes the control word. Keep the delimiter in all
    // other contexts so a following word or space survives the export.
    let part = if part == r"\S{}"
        && next
            .first()
            .is_some_and(|n| n.kind == "text" && n.text.starts_with(|c: char| c.is_ascii_digit()))
    {
        r"\S"
    } else {
        part
    };
    // amsthm defers its heading to the first text run. A forced break
    // before that run needs a line, including directly after a label.
    if s.kind == "line-break" && (out.is_empty() || out.ends_with('\n')) {
        out.push_str(r"\leavevmode");
    }
    // Hyperref wraps a number in link nodes. XeCJK cannot see the
    // script change at either end. Restore pTeX's inter-script glue
    // at Japanese letters only. Keep punctuation and explicit spaces.
    let number = (s.kind == "page"
        || (s.kind == "auto-ref" && matches!(s.family, "tex-number" | "tex-plain-number")))
        && index.metrics.is_some_and(article::Metrics::jsclasses);
    if number && out.ends_with(japanese_letter) {
        out.push_str(r"\CJKecglue{}");
    }
    out.push_str(part);
    if number
        && next
            .first()
            .is_some_and(|t| t.kind == "text" && t.text.starts_with(japanese_letter))
    {
        out.push_str(r"\CJKecglue{}");
    }
}

fn take_text(spans: &mut &[Span], index: &mut Index) -> Tex {
    take_lines(spans, index, false)
}

fn write_item(
    body: &mut String,
    spans: &mut &[Span],
    index: &mut Index,
    description: bool,
) -> Result<(), String> {
    let label = if let Some((_, tail)) = spans.split_first().filter(|(s, _)| s.kind == "term-start")
    {
        *spans = tail;
        let term = take_text(spans, index)?;
        let (_, rest) = spans
            .split_first()
            .filter(|(s, _)| s.kind == "term-end")
            .ok_or("missing end of item label")?;
        *spans = rest;
        Some(if term.contains(']') {
            format!("{{{term}}}")
        } else {
            term
        })
    } else {
        description.then(String::new)
    };
    let text = take_text(spans, index)?;
    start_line(body);
    if let Some(title) = label {
        writeln!(body, r"\item[{title}] {}", text.trim_start()).unwrap();
    } else {
        // A citation or literal bracket at the start of the text must
        // not be consumed as \item's optional label.
        let guard = if text.trim_start().starts_with('[') {
            "{}"
        } else {
            ""
        };
        writeln!(body, r"\item {guard}{text}").unwrap();
    }
    Ok(())
}

// Keep one \emph around the entire BibTeX title. Reopening it
// around the formula inserts extra italic corrections at both ends.
fn work_text(spans: &[Span], index: &mut Index, ams: bool) -> Result<Entry, String> {
    let mut out = Entry::default();
    for mut group in spans.chunk_by(|a, b| {
        matches!(a.family, "tex-emph" | "tex-italic" | "tex-strong")
            && (a.family == b.family || a.family == "tex-emph" && b.family == "tex-emph-corrected")
    }) {
        if group[0].kind == "work-credit" {
            if ams {
                out.credit(&group[0].text)?;
            }
        } else if group.len() > 1 && group.iter().any(|s| s.kind == "inline") {
            let mut plain = group.to_vec();
            for span in &mut plain {
                span.family = "";
            }
            let body = take_text(&mut plain.as_slice(), index)?;
            out.text
                .push_str(&text_style(group.last().unwrap().family, body));
        } else {
            out.text.push_str(&take_text(&mut group, index)?);
        }
    }
    Ok(out)
}

fn take_lines(spans: &mut &[Span], index: &mut Index, centered: bool) -> Tex {
    let mut out = String::new();
    while let Some((first, mut tail)) = spans.split_first() {
        if centered && first.kind == "line-break" && first.text.is_empty() {
            // amsart centers each line. jsclasses puts each author in a
            // tabular where \\ ends the row and \newline does not.
            push_inline(&mut out, first, tail, "\\\\\n", index);
            if tail
                .first()
                .is_some_and(|s| s.kind == "text" && s.text.trim_start().starts_with(['[', '*']))
            {
                out.push_str("{}");
            }
        } else if let Some(part) = inline_run(first, &mut tail, index, None)? {
            push_inline(&mut out, first, tail, &part, index);
        } else {
            break;
        }
        *spans = tail;
    }
    Ok(out)
}

fn heading_text(spans: &mut &[Span], index: &mut Index) -> Tex {
    let metrics = index.metrics.take();
    let heading = std::mem::replace(&mut index.heading, true);
    let title = take_text(spans, index);
    index.heading = heading;
    index.metrics = metrics;
    title
}

// A color pop in vertical mode hides the last skip from \addvspace.
// Preserve it *after* the last complete paragraph of the section's
// color group, before a following appendix or heading. A partial run
// of that color still belongs to the ordinary inline writer.
fn section_prose(
    spans: &mut &[Span],
    ink: [u8; 3],
    index: &mut Index,
    body: &mut String,
) -> Result<(), String> {
    let mut cursor = *spans;
    if cursor.first().is_some_and(|s| s.kind == "whole") {
        cursor = &cursor[1..];
    }
    let mut grouped = false;
    while let [p, rest @ ..] = cursor {
        if p.kind != "paragraph" || !p.family.is_empty() || !p.text.is_empty() {
            break;
        }
        let end = rest
            .iter()
            .position(|s| {
                matches!(
                    s.kind,
                    "paragraph" | "statement-end" | "references-start" | "whole"
                )
            })
            .unwrap_or(rest.len());
        let (runs, next) = rest.split_at(end);
        // Citation keys have no ink field. Their brackets and surrounding
        // text inherit the section color. Leave the keys to inline_run so
        // a complete bracketed list still produces a single \cite.
        if !runs.iter().any(|s| s.article_ink == Some(ink))
            || !runs.iter().all(|s| match (s.kind, s.family) {
                ("text" | "inline", _) => s.article_ink == Some(ink),
                ("ref", "tex-bib") | ("citation", _) => true,
                _ => false,
            })
        {
            break;
        }
        let plain: Vec<_> = runs
            .iter()
            .map(|s| Span {
                article_ink: None,
                ..s.clone()
            })
            .collect();
        let mut content = plain.as_slice();
        write!(body, "\n\n{}", take_text(&mut content, index)?).unwrap();
        if !content.is_empty() {
            return Err("expected inline section text".into());
        }
        grouped = true;
        *spans = next;
        cursor = next;
    }
    if grouped {
        body.push_str("\n\n");
    }
    Ok(())
}

// A blank line is a paragraph break in TeX. A display after an item or
// theorem needs a line of its own, without adding an empty paragraph.
fn start_line(body: &mut String) {
    if !body.is_empty() && !body.ends_with('\n') {
        body.push('\n');
    }
}

// A paragraph boundary following an abstract needs just the blank
// line the next paragraph already supplies. A display has its own
// paragraph-spacing policy and still uses the explicit marker.
fn continues_after_abstract(spans: &mut &[Span]) -> bool {
    if let [gap, next, ..] = *spans
        && gap.kind == "statement-end"
        && gap.family == "layout"
        && gap.name == "new-par"
        && next.kind == "paragraph"
    {
        *spans = &spans[1..];
        return false;
    }
    true
}

fn close_lists(lists: &mut Vec<&str>, depth: usize, body: &mut String) {
    while lists.len() > depth {
        start_line(body);
        writeln!(body, "\\end{{{}}}", lists.pop().unwrap()).unwrap()
    }
}
// TeX consumes the printable rectangle, not the line-by-line PDF guides.
#[derive(Default)]
struct Paper {
    media: Dimensions,
    grid: Option<(u8, String)>,
    page: Option<ArticlePage>,
    structure: structured::Structure,
    index: Index,
    title: String,
    date: String,
    authors: Vec<String>,
    before_title: String,
    title_abstract: String,
    front: String,
    body: String,
    statements: article::Statements,
    headings: article::headings::Headings,
    index_rows: imported_table::IndexRows,
    catalogue: bool,
    outline: bool,
}
impl Paper {
    fn assemble(&mut self, mut spans: &[Span]) -> Result<(), String> {
        let mut opened = Vec::new();
        let mut wide = false;
        let mut lists = Vec::new();
        let mut sequences = Vec::<article::lists::Group<'_>>::new();
        let mut list_style = None;
        let mut heading = None;
        let mut noindent = false;
        let mut continue_prose = false;
        let mut after_run_in = false;
        let mut lesson_end: Option<usize> = None;
        let mut local_heading = None;
        let mut code_caption = None;
        let mut heading_bookmark = None;
        let mut in_proof = false;
        let mut claim_number = None;
        let mut environments = Vec::new();
        let mut interlude = false;
        let mut short_appendices = Vec::new();
        let mut abstract_start = None;
        let mut front_skip = None;
        let mut groups = Vec::new();
        let mut callouts = Vec::new();
        let mut columns = None;
        let mut minipages = article::minipage::Minipages::default();
        // A named font size leaves the class's paragraph glue alone.
        // A later reset is needed only after an explicit override.
        let uses_class_gap = !spans.iter().any(|s| {
            s.family == "layout"
                && s.name
                    .strip_prefix("body ")
                    .and_then(|body| body.split_once(' '))
                    .is_some_and(|(_, gap)| gap != "0")
        });
        let mut in_algorithm = false;
        let Self {
            page,
            structure,
            index,
            title,
            date,
            authors,
            before_title,
            title_abstract,
            front,
            body,
            statements,
            headings,
            index_rows,
            catalogue,
            outline,
            media: _,
            grid: _,
        } = self;
        let mut works = manual::List::collect(spans, index)?;
        while let Some((part, tail)) = spans.split_first() {
            spans = tail;
            let data = &part.text;
            let kind = part.kind;
            if kind == "statement-end"
                && matches!(part.family, "counter-prefix" | "equation-within")
            {
                structure.counter_setting(part)?;
                continue;
            }
            let follows_title = std::mem::take(&mut after_run_in);
            // Displays and jsclasses lists can occur mid-paragraph.
            // The explicit new-par or paragraph-start marker below records
            // a genuine break before the next line of prose.
            let continued = std::mem::replace(
                &mut continue_prose,
                kind == "display" && (page.is_some() || structure.ams.is_some()),
            );
            // The jsclasses importer also uses statement-end as a
            // nonprinting marker. Only after-statement ends a theorem.
            if kind == "statement-end" && part.family == "layout" && part.name != "after-statement"
            {
                if let Some(spec) = part.name.strip_prefix("bookmarks ") {
                    headings.settings = Some(bookmarks::Settings::read(spec)?);
                    continue;
                }
                if let Some(spec) = part.name.strip_prefix("bookmark ") {
                    headings.bookmark(Some(bookmarks::standalone(spec)?), "", body)?;
                    continue;
                }
                if let Some(spec) = part.name.strip_prefix("heading-bookmark ") {
                    if heading_bookmark.replace(bookmarks::entry(spec)?).is_some() {
                        return Err("duplicate heading bookmark".into());
                    }
                    continue;
                }
                if let Some(spec) = part.name.strip_prefix("local-heading ") {
                    if local_heading.is_some() || page.is_none() {
                        return Err("expected a single heading style in a Japanese article".into());
                    }
                    local_heading = Some(headings.use_style(spec)?);
                    continue;
                }
                if part.name.starts_with("ref-name ") || part.name.starts_with("ref-style") {
                    index.names.read(part.name)?;
                    continue;
                }
                if let Some(keys) = part.name.strip_prefix("nocite ") {
                    for name in keys.split(',').map(str::trim) {
                        index.cite(name);
                    }
                    continue;
                }
                if let Some(tag) = part.name.strip_prefix("algorithm ") {
                    algorithm::write(body, tag, &mut spans, index, &mut in_algorithm)?;
                    continue;
                }
                if let Some(tag) = part.name.strip_prefix("multicol ") {
                    match tag {
                        "end" => {
                            let depth = columns.take().ok_or("no columns to close")?;
                            close_lists(&mut lists, depth, body);
                            body.push_str("\n\\end{multicols}\n\\endgroup\n");
                        }
                        "break" if columns.is_some() => body.push_str("\n\\columnbreak\n"),
                        _ => {
                            if columns.replace(lists.len()).is_some() {
                                return Err("nested columns".into());
                            }
                            let args = tag.strip_prefix("begin ").ok_or("expected column count")?;
                            let (n, gap) =
                                yu_core::typeset::pdf::mixed::multicol::dimensions(args)?;
                            writeln!(body, "\n\\begingroup\\setlength{{\\columnsep}}{{{gap}bp}}\n\\begin{{multicols}}{{{n}}}").unwrap();
                        }
                    }
                    continue;
                }
                if let Some(tag) = part.name.strip_prefix("callout ") {
                    if tag == "end" {
                        let depth = callouts.pop().ok_or("unmatched callout end")?;
                        close_lists(&mut lists, depth, body);
                        body.push_str("\n\\end{tcolorbox}\n");
                    } else {
                        if callouts.len() >= 12 {
                            return Err("too many nested callouts".into());
                        }
                        callouts.push(lists.len());
                        callout::open(body, tag, &mut spans, index)?;
                    }
                    continue;
                }
                if part.name.starts_with("gap ") {
                    let skip = article::gap(part.name)?;
                    let skip = page.as_ref().map_or(skip, |p| p.unscaled(skip));
                    if spans.first().is_some_and(|p| {
                        p.kind == "paragraph"
                            && p.text == "front"
                            && (p.name.starts_with("subtitle")
                                || !date.is_empty()
                                    && p.name.split_ascii_whitespace().next() == Some("date"))
                    }) {
                        front_skip = Some(skip);
                    } else {
                        writeln!(body, "\n\\par\\vspace{{{skip:.4}bp}}").unwrap();
                    }
                    continue;
                }
                // Implicit lists close at paragraph boundaries. Do not let
                // an itemize straddle either end of a samepage environment.
                if matches!(
                    part.name,
                    "list-group" | "qed-row" | "new-par" | "group same"
                ) || part.name.starts_with("group emergency ")
                    || part.name == "endgroup"
                        && matches!(
                            groups.last(),
                            Some(groups::Group::Same | groups::Group::Emergency)
                        )
                    || part.name.starts_with("after-proof ")
                {
                    close_lists(&mut lists, 0, body);
                    list_style = None;
                }
                if part.name.starts_with("proof ") {
                    in_proof = true;
                } else if part.name.starts_with("after-proof ") {
                    in_proof = false;
                }
                // In jsbook, \frontmatter before the title starts Roman
                // numbering on the title leaf. Moving it after \maketitle
                // may insert a blank leaf and reset the first contents page.
                let destination = if part.name == "frontmatter"
                    && body.trim().is_empty()
                    && front.is_empty()
                    && title.is_empty()
                    && date.is_empty()
                    && authors.is_empty()
                {
                    &mut *before_title
                } else {
                    &mut *body
                };
                if minipages.marker(part.name, &mut lists, destination)? {
                    noindent = false;
                    heading = None;
                    list_style = None;
                    continue;
                }
                if article::layout_marker(
                    part.name,
                    &mut spans,
                    page.as_ref(),
                    minipages.active()
                        || uses_class_gap && page.as_ref().is_some_and(ArticlePage::is_native),
                    destination,
                    &mut noindent,
                )? {
                    continue;
                }
                if let Some(mode) = part.name.strip_prefix("group ") {
                    let group = groups::Group::open(&groups, mode, body, index)?;
                    // These openers already supply the paragraph break.
                    continue_prose =
                        matches!(group, groups::Group::Same | groups::Group::Emergency);
                    if matches!(group, groups::Group::Quote(_)) {
                        index.ams_quote = structure.ams.is_some();
                        // The environment starts the first paragraph. Keep
                        // the optional local size inside it, on its own line.
                        body.push('\n');
                        if let [size, tail @ ..] = spans
                            && size.kind == "statement-end"
                            && size.family == "layout"
                            && let Some(n) = size.name.strip_prefix("end-size ")
                        {
                            if let Some(page) = page.as_ref() {
                                page.font(body, n)?;
                            } else if structure.ams.is_some() {
                                let command = n
                                    .parse()
                                    .ok()
                                    .and_then(article::size_command)
                                    .ok_or("invalid AMS quote size")?;
                                write!(body, "\\{command}").unwrap();
                            } else {
                                return Err("unexpected quote size".into());
                            }
                            body.push('\n');
                            spans = tail;
                        }
                        if let [p, tail @ ..] = spans
                            && p.kind == "paragraph"
                            && p.family.is_empty()
                        {
                            spans = tail;
                        }
                    }
                    groups.push(group);
                    continue;
                }
                if part.name == "endgroup" {
                    groups
                        .pop()
                        .ok_or("unmatched end of paragraph group")?
                        .close(body);
                    index.ams_quote = structure.ams.is_some()
                        && groups.iter().any(|g| matches!(g, groups::Group::Quote(_)));
                    continue;
                }
                if let Some(spec) = part.name.strip_prefix("graph ") {
                    close_lists(&mut lists, 0, body);
                    // A standalone picture is a centered display. An in-text
                    // float gets its vertical space from the surrounding group.
                    let left = spec.starts_with("left|");
                    let boxed = !left && !groups.is_empty() && !groups::centered_float(&groups);
                    if left {
                        body.push_str("\n\\par\\noindent ");
                    } else if groups.is_empty() {
                        body.push_str("\n\\begin{center}\n");
                    } else if boxed {
                        body.push_str("\n\\par\\noindent\\makebox[\\linewidth][c]{%\n");
                    } else if !body.ends_with('\n') {
                        body.push_str("\n\\par\n");
                    }
                    body.push_str(&imported_diagram::render(
                        spec,
                        &mut spans,
                        index,
                        ArticlePage::metrics(page.as_ref()),
                    )?);
                    if left {
                        body.push_str("\\par\n");
                    } else if boxed {
                        body.push_str("%\n}\\par\n");
                    } else if groups.is_empty() {
                        if minipages.active()
                            && let Some(page) = page.as_ref()
                        {
                            page.picture_caption(&mut spans, index, body)?;
                        }
                        body.push_str("\n\\end{center}\n");
                    } else {
                        groups::end_object(body, &spans);
                    }
                    continue;
                }
                if let Some(spec) = part.name.strip_prefix("table ") {
                    close_lists(&mut lists, 0, body);
                    if imported_table::long(spec) {
                        imported_table::before_longtable(body, index);
                    } else if groups::centered_float(&groups) && !body.ends_with('\n') {
                        body.push_str("\n\\par\n");
                    }
                    body.push_str(&imported_table::render(
                        spec,
                        &mut spans,
                        index,
                        ArticlePage::metrics(page.as_ref()),
                        structure.ams.as_ref().map(|a| a.size),
                        if follows_title {
                            imported_table::Placement::AfterRunIn
                        } else if groups::centered_float(&groups) {
                            imported_table::Placement::CenteredFloat
                        } else if page.as_ref().is_some_and(ArticlePage::is_native)
                            && groups.is_empty()
                        {
                            imported_table::Placement::Centered
                        } else {
                            imported_table::Placement::Body
                        },
                    )?);
                    continue;
                }
                if part.name.starts_with("line qed ") {
                    body.push_str(r"\ensuremath{\square}");
                }
                continue;
            }
            if noindent && matches!(kind, "text" | "inline") {
                noindent = false;
                body.push_str(r"\noindent ");
            }
            if !matches!(kind, "list-start" | "list-item") {
                close_lists(&mut lists, 0, body);
                list_style = None;
            }
            // A bibliography starts its own LaTeX list. End any preceding
            // manuscript list before opening or closing that environment.
            if works.write(part, &mut spans, page.as_ref(), index, body)? {
                continue;
            }
            match kind {
                "statement-end" if part.family == "list" => {
                    if part.name == "end" {
                        sequences.pop().ok_or("unmatched list end")?.finish(body)?;
                    } else {
                        if sequences.len() >= 4 {
                            return Err("unsupported list depth".into());
                        }
                        sequences.push(article::lists::Group::begin(
                            body,
                            part.name,
                            data == "italic",
                        )?);
                    }
                }
                "list-start" | "list-item" if part.family == "sequence" => {
                    let explicit = spans.first().is_some_and(|s| s.kind == "term-start");
                    sequences
                        .last_mut()
                        .ok_or("item outside a list")?
                        .item(part, explicit)?;
                    write_item(body, &mut spans, index, part.name == "description")?;
                }
                "amsart" if structure.ams.is_none() && page.is_none() => {
                    structure.ams = Some(structured::Ams::parse(data)?);
                }
                "cm-accents" if !structure.cm_accents && page.is_none() => {
                    structure.cm_accents = true;
                }
                "abstract-start" if abstract_start.is_none() => {
                    abstract_start = Some((body.len(), data, part.family == "column"));
                }
                "abstract-end" => {
                    let (start, name, column) =
                        abstract_start.take().ok_or("unexpected end of abstract")?;
                    let text = body.split_off(start);
                    let target = if let Some(page) = page.as_ref() {
                        if !column && page.abstract_before_title(title.is_empty(), body) {
                            &mut *title_abstract
                        } else {
                            continue_prose = !column && continues_after_abstract(&mut spans);
                            &mut *body
                        }
                    } else {
                        &mut *front
                    };
                    start_line(target);
                    let book = page
                        .as_ref()
                        .is_some_and(|p| p.is_native() && p.class == Class::Book);
                    if !book && page.as_ref().is_some_and(|p| name != p.abstract_name()) {
                        writeln!(
                            target,
                            r"\renewcommand{{\abstractname}}{{{}}}",
                            escape(name)?
                        )
                        .unwrap();
                    }
                    target.push_str("\\begin{abstract}\n");
                    if book && !name.is_empty() {
                        writeln!(target, r"\textbf{{{}}}\par", escape(name)?).unwrap();
                    }
                    writeln!(target, "{}\n\\end{{abstract}}", text.trim()).unwrap();
                }
                "claim-number" => claim_number = Some(data),
                "theorem-start" => {
                    let [info, rest @ ..] = spans else {
                        return Err("missing theorem details".into());
                    };
                    if info.kind != "theorem-info" {
                        return Err("expected theorem details".into());
                    }
                    spans = rest;
                    let claim = claim_number.take();
                    let named_claim =
                        claim.is_some() && page.as_ref().is_some_and(ArticlePage::is_native);
                    let env = structure.environment(part, info.family, claim.is_some())?;
                    let label = index.label(part.name, part.family, data)?;
                    if named_claim && !part.name.is_empty() {
                        index.named_claims.insert(part.name.into());
                    }
                    let note = structured::note(&mut spans, index, &info.text, None)?;
                    if let Some(n) = claim {
                        structure.claim(n, &env, named_claim, body)?;
                    }
                    part.statement_color(body);
                    write!(body, "\n\\begin{{{env}}}{note}{label}").unwrap();
                    // amsthm defers a head until the first paragraph. If
                    // another theorem starts there, hyperref would emit the
                    // inner destination twice and lose the outer one.
                    if spans
                        .iter()
                        .find(|s| s.kind != "paragraph")
                        .is_some_and(|s| matches!(s.kind, "theorem-start" | "proof-start"))
                    {
                        body.push_str(r"\leavevmode");
                    }
                    // A JS claim is already in horizontal mode. Starting its
                    // text on another source line adds a word space after the label.
                    if !named_claim {
                        body.push('\n');
                    }
                    if claim.is_some()
                        && let Some(page) = &page
                    {
                        let text = take_text(&mut spans, index)?;
                        let gap = page.font_metrics().escape("　")?;
                        if let Some((before, link)) = text.rsplit_once(&gap)
                            && (link.contains(r"\pageref{") || link.contains(r"\pageref*{"))
                        {
                            write!(body, r"{before}\hfill{{}}{link}").unwrap();
                        } else {
                            body.push_str(&text);
                        }
                    }
                    environments.push((env, part.article_ink.is_some()));
                }
                "proof-start" => {
                    let upright = part.name.strip_prefix("upright ");
                    let caption = structure.proof_caption(upright.unwrap_or(part.name))?;
                    let note = structured::note(
                        &mut spans,
                        index,
                        data,
                        Some((&caption, upright.is_some())),
                    )?;
                    part.statement_color(body);
                    writeln!(body, "\n\\begin{{proof}}{note}").unwrap();
                    if part.family == "manual"
                        && !spans
                            .iter()
                            .take_while(|s| s.kind != "proof-end")
                            .any(|s| s.family == "layout" && s.name.starts_with("qed-line "))
                    {
                        body.push_str("\\renewcommand{\\qedsymbol}{}\n");
                    }
                    environments.push(("proof".to_owned(), part.article_ink.is_some()));
                    in_proof = true;
                }
                "proof-end" | "theorem-end" => {
                    let (env, colored) =
                        environments.pop().ok_or("unmatched end of environment")?;
                    if (env == "proof") != (kind == "proof-end") {
                        return Err("mismatched environment".into());
                    }
                    if !body.ends_with('\n') {
                        body.push('\n');
                    }
                    writeln!(body, "\\end{{{env}}}").unwrap();
                    if colored {
                        body.push_str("\\endgroup\n");
                    }
                    in_proof = environments.iter().any(|(s, _)| s == "proof");
                }
                "statement-end" if part.family == "paragraph-start" => body.push_str("\n\n"),
                "paper" => {
                    *page = ArticlePage::from_span(part, index);
                    index.metrics = page.as_ref().map(ArticlePage::font_metrics);
                }
                "paragraph" if part.family == "layout" && part.name.starts_with("index-row ") => {
                    index_rows.write(&part.name["index-row ".len()..], &mut spans, index, body)?;
                }
                "paragraph"
                    if part.family == "layout" && part.name.starts_with("formula-entry ") =>
                {
                    body.push_str(&imported_table::formula(
                        &part.name["formula-entry ".len()..],
                        &mut spans,
                        index,
                    )?);
                }
                "paragraph"
                    if part.family == "layout"
                        && matches!(part.name, "caption-star-figure" | "caption-star-table") =>
                {
                    let env = part.name.trim_start_matches("caption-star-");
                    let text = take_text(&mut spans, index)?;
                    index.caption_package = true;
                    if !body.ends_with('\n') {
                        body.push('\n');
                    }
                    if let Some(owner) = groups::active(&groups) {
                        if env != owner {
                            return Err("caption does not match its floating environment".into());
                        }
                        writeln!(body, r"\caption*{{{}}}", text.trim()).unwrap();
                    } else {
                        writeln!(
                            body,
                            r"\begingroup\captionof*{{{env}}}{{{}}}\endgroup\par",
                            text.trim()
                        )
                        .unwrap();
                    }
                }
                "paragraph"
                    if part.family == "layout"
                        && matches!(part.name, "caption" | "long-caption" | "colon-caption") =>
                {
                    let long = part.name == "long-caption";
                    index.caption_package |= part.name == "colon-caption";
                    let (heading, rest) = spans
                        .split_first()
                        .filter(|(h, _)| h.kind == "heading")
                        .ok_or("missing caption heading")?;
                    let env = match heading.family {
                        "texdoc-figure" | "texchap-figure" => "figure",
                        "texdoc-table" | "texchap-table" => "table",
                        _ => return Err("invalid caption family".into()),
                    };
                    // The imported one-zw gap separates the number and caption.
                    // LaTeX's caption command already inserts its own separator.
                    spans = match rest {
                        [sep, tail @ ..]
                            if long
                                && sep.kind == "text"
                                && sep.family == "layout"
                                && sep.name == "long-separator" =>
                        {
                            tail
                        }
                        [gap, tail @ ..]
                            if !long
                                && gap.kind == "glue"
                                && gap.text.split_whitespace().next() == Some("900") =>
                        {
                            tail
                        }
                        _ => rest,
                    };
                    if heading.family.starts_with("texdoc-") {
                        index.document_captions.insert(env);
                    }
                    let label = index.label(heading.name, env, &heading.text)?;
                    let caption = take_text(&mut spans, index)?;
                    let name = escape(heading.text.trim())?;
                    if let Some(owner) = groups::active(&groups) {
                        if env != owner || long {
                            return Err("caption does not match its floating environment".into());
                        }
                        if !body.ends_with('\n') {
                            body.push('\n');
                        }
                        let japanese_label = page
                            .as_ref()
                            .is_some_and(|p| !p.english || !p.standard_article());
                        let default = match (japanese_label, env) {
                            (true, "figure") => "図",
                            (true, _) => "表",
                            (false, "figure") => "Figure",
                            (false, _) => "Table",
                        };
                        if name != default {
                            writeln!(body, r"\renewcommand{{\{env}name}}{{{name}}}").unwrap();
                        }
                        writeln!(body, r"\caption{{{}}}{label}", caption.trim()).unwrap();
                        continue;
                    }
                    if long
                        && env == "table"
                        && let Some(spec) = spans
                            .first()
                            .and_then(imported_table::signal)
                            .and_then(|s| s.strip_prefix("table "))
                            .filter(|s| imported_table::long(s))
                    {
                        spans = &spans[1..];
                        imported_table::before_longtable(body, index);
                        body.push_str(&imported_table::render(
                            spec,
                            &mut spans,
                            index,
                            ArticlePage::metrics(page.as_ref()),
                            structure.ams.as_ref().map(|a| a.size),
                            imported_table::Placement::LongCaption(&name, caption.trim(), &label),
                        )?);
                        continue;
                    }
                    writeln!(
                        body,
                        r"\par\begingroup\renewcommand{{\{env}name}}{{{name}}}
\captionof{{{env}}}{{{}}}{label}\endgroup\par",
                        caption.trim()
                    )
                    .unwrap();
                }
                "paragraph" if data == "front" => {
                    // Let the class set the standard title, date and author
                    // sizes. Preserve explicit point sizes and custom roles.
                    let native = page.as_ref().is_some_and(ArticlePage::class_title);
                    let subtitle = native
                        .then(|| article::subtitle_command(part.name))
                        .flatten();
                    index.class_front = subtitle.is_some()
                        || native
                            && matches!(part.name, "title" | "author" | "date" | "affiliation");
                    let role = if part.family == "layout" {
                        part.name.split_ascii_whitespace().next().unwrap_or("")
                    } else {
                        part.family
                    };
                    let centered = role == "author" || structure.ams.is_some() && role == "title";
                    let text = structured::front_text(&mut spans, index, centered)?;
                    index.class_front = false;
                    if let Some(ams) = &mut structure.ams
                        && ams.credit(part, &text)?
                    {
                        continue;
                    }
                    match role {
                        "title" if title.is_empty() => *title = text,
                        "subtitle" if !title.is_empty() => {
                            title.push_str(r"\\");
                            if let Some(gap) = front_skip.take() {
                                write!(title, "[{gap:.4}bp]").unwrap();
                            }
                            match subtitle {
                                Some((name, true)) => write!(title, r"{{\{name} {text}}}"),
                                // An ordinary continuation uses the title's own size.
                                Some(("LARGE", false)) | None => write!(title, "{{{text}}}"),
                                Some((name, false)) => write!(title, r"\{name} {text}"),
                            }
                            .unwrap();
                        }
                        "author" => authors.push(text),
                        "date" if page.is_some() => {
                            if !date.is_empty() {
                                date.push_str(r"\\");
                                if let Some(gap) = front_skip.take() {
                                    write!(date, "[{gap:.4}bp]").unwrap();
                                }
                            }
                            date.push_str(&text);
                        }
                        "affiliation" if page.is_some() && date.is_empty() => *date = text,
                        "affiliation" => {
                            writeln!(front, "\\begin{{center}}{text}\\end{{center}}").unwrap()
                        }
                        "abstract" => {
                            writeln!(front, "\\begin{{abstract}}\n{text}\n\\end{{abstract}}")
                                .unwrap()
                        }
                        _ => writeln!(front, "{text}\\par").unwrap(),
                    }
                }
                "listing-caption" | "listing-caption-small" => {
                    code_caption = listing::caption(part, &mut spans, index, body)?;
                }
                "code-block" => {
                    heading = None;
                    noindent = false;
                    // Keep literal lines out of preamble inference, bibliography
                    // expansion and reference substitution.
                    write!(body, "\n\n\0listing:{}\0\n\n", index.listings.len()).unwrap();
                    index
                        .listings
                        .push(listing::environment(part, code_caption.take())?);
                }
                "paragraph" => {
                    if part.family == "layout" && matches!(part.name, "flushright" | "flushleft") {
                        let env = part.name;
                        let continuation = format!("{env} next");
                        let mut lines = take_lines(&mut spans, index, true)?;
                        while let [p, tail @ ..] = spans {
                            if p.kind != "paragraph"
                                || p.family != "layout"
                                || p.name != continuation
                            {
                                break;
                            }
                            spans = tail;
                            lines.push_str("\n\n");
                            lines.push_str(&take_lines(&mut spans, index, true)?);
                        }
                        if !lines.trim().is_empty() {
                            let compact = page.as_ref().is_some_and(|page| page.compact_trivlist());
                            // A blank paragraph here adds \partopsep to
                            // both ends of the list in article.cls.
                            start_line(body);
                            if compact {
                                body.push_str("\\begingroup\n\\setlength{\\topsep}{0pt}\\setlength{\\partopsep}{0pt}\n");
                            }
                            writeln!(body, "\\begin{{{env}}}\n{lines}\n\\end{{{env}}}").unwrap();
                            if compact {
                                body.push_str("\\endgroup\n");
                            }
                        }
                        heading = None;
                        noindent = false;
                        continue;
                    }
                    // An amsart document has no ArticlePage. Consume only
                    // the centered lines here so a following proof or
                    // ordinary paragraph keeps its own scope.
                    if structure.ams.is_some() && part.family == "layout" && part.name == "center" {
                        let mut lines = take_lines(&mut spans, index, true)?;
                        while let [p, tail @ ..] = spans {
                            if p.kind != "paragraph" || p.family != "layout" || p.name != "center" {
                                break;
                            }
                            spans = tail;
                            lines.push_str("\\par\n");
                            lines.push_str(&take_lines(&mut spans, index, true)?);
                        }
                        if !lines.trim().is_empty() {
                            start_line(body);
                            writeln!(body, "\\begin{{center}}\n{lines}\n\\end{{center}}").unwrap();
                        }
                        heading = None;
                        noindent = false;
                        continue;
                    }
                    if part.family == "layout"
                        && matches!(part.name, "summary-title" | "section-star")
                        && let Some(page) = page.as_ref()
                        && let Some(text) = page.legacy_abstract(part.name, &mut spans, index)?
                    {
                        let target = if part.name != "section-star"
                            && page.abstract_before_title(title.is_empty(), body)
                        {
                            &mut *title_abstract
                        } else {
                            continue_prose =
                                part.name != "section-star" && continues_after_abstract(&mut spans);
                            &mut *body
                        };
                        start_line(target);
                        writeln!(
                            target,
                            "\\begin{{abstract}}\n{}\n\\end{{abstract}}",
                            text.trim()
                        )
                        .unwrap();
                        heading = None;
                        noindent = false;
                        continue;
                    }
                    if part.family == "layout"
                        && let Some(page) = page.as_ref()
                        && page.block(part.name, &mut spans, index, body)?
                    {
                        heading = None;
                        noindent = false;
                        continue;
                    }
                    heading = (part.family == "layout").then_some(part.name);
                    if !continued || heading.is_some() || noindent {
                        body.push_str("\n\n");
                    }
                    // A paragraph containing only destinations does not
                    // enter horizontal mode. Prefixing it with \noindent
                    // would add a blank line before the following block.
                    if std::mem::take(&mut noindent) && !article::points_only(spans) {
                        body.push_str(r"\noindent ");
                    }
                }
                "statement-end" if part.family == "contents-entry" => {
                    if !matches!(
                        part.name,
                        "part" | "chapter" | "section" | "subsection" | "subsubsection"
                    ) {
                        return Err("invalid contents level".into());
                    }
                    start_line(body);
                    writeln!(
                        body,
                        r"\phantomsection\addcontentsline{{toc}}{{{}}}{{{}}}",
                        part.name,
                        text::heading(data)?
                    )
                    .unwrap();
                }
                "statement-end" if matches!(part.family, "set-counter" | "add-counter") => {
                    headings.resets_counters = true;
                    let cmd = if part.family == "set-counter" {
                        "setcounter"
                    } else {
                        "addtocounter"
                    };
                    if !matches!(
                        part.name,
                        "part"
                            | "chapter"
                            | "section"
                            | "subsection"
                            | "subsubsection"
                            | "equation"
                            | "figure"
                            | "table"
                    ) {
                        return Err("unknown document counter".into());
                    }
                    let value = data
                        .parse::<i32>()
                        .ok()
                        .filter(|n| (-999999..=999999).contains(n))
                        .ok_or("invalid document counter")?;
                    writeln!(body, "\n\\{cmd}{{{}}}{{{value}}}", part.name).unwrap();
                }
                "statement-end" if part.family == "section-series" => {
                    if interlude {
                        body.push_str("\n\\endgroup\n");
                    }
                    article::interlude(body, data)?;
                    interlude = true;
                }
                "statement-end" if part.family == "tex-appendix" => {
                    if std::mem::take(&mut interlude) {
                        body.push_str("\n\\endgroup\n");
                    }
                    body.push_str("\n\\appendix\n");
                    if matches!(part.name, "ja" | "ja-short")
                        && page
                            .as_ref()
                            .is_some_and(|p| p.class == Class::Article && !p.is_native())
                    {
                        // Japanese articles include the prefix in references
                        // and equation tags, but not in subsection numbers.
                        body.push_str(
                            r"\renewcommand{\thesection}{付録\Alph{section}}
\renewcommand{\thesubsection}{\Alph{section}.\arabic{subsection}}
",
                        );
                    }
                    if part.name == "ja-heading" {
                        // Keep \thesection bare for labels, subordinate
                        // counters, bookmarks and the table of contents.
                        body.push_str(
                            r"\renewcommand{\thesection}{\Alph{section}}
\makeatletter
\renewcommand{\@seccntformat}[1]{%
  \expandafter\ifx\csname #1\endcsname\section 付録\fi
  \csname the#1\endcsname\quad}
\makeatother
",
                        );
                    }
                    if part.name == "ja-short" {
                        short_appendices.push(body.len());
                    }
                }
                "section" | "listed-section" | "division" => {
                    let label = index.label(part.name, part.family, "")?;
                    let role = heading.take();
                    let (cmd, mut star) = article::heading(role, part, page.as_ref())?;
                    if let Some((name, level)) = local_heading.take() {
                        if star != "*"
                            || !label.is_empty()
                            || !data.is_empty()
                            || kind == "listed-section"
                        {
                            return Err("expected an unnumbered local heading".into());
                        }
                        let anchor = if let Some((key, rest)) = spans.split_first()
                            && key.kind == "caption"
                            && key.family == "texpoint"
                            && key.text.is_empty()
                        {
                            spans = rest;
                            index.label(key.name, key.family, "")?
                        } else {
                            String::new()
                        };
                        let text = heading_text(&mut spans, index)?;
                        writeln!(body, "\\{name}{{{level}}}{{{text}}}{anchor}").unwrap();
                        continue;
                    }
                    if cmd == "chapter" && std::mem::take(&mut interlude) {
                        body.push_str("\n\\endgroup\n");
                    }
                    let listed = kind == "listed-section";
                    if listed || (role.is_none() && kind == "section" && data.is_empty()) {
                        star = "*";
                    }
                    if star.is_empty() {
                        let depth = match cmd {
                            "subparagraph" => 5,
                            "paragraph" => 4,
                            "subsubsection" => 3,
                            _ => 0,
                        };
                        structure.numbered_depth = structure.numbered_depth.max(depth);
                    }
                    // A rich title carries an empty heading marker and its
                    // inline spans. Keep math and styling inside the TeX
                    // heading, letting the class choose its own type size.
                    let text = if listed || data.is_empty() {
                        heading_text(&mut spans, index)?
                    } else {
                        text::heading(data)?
                    };
                    let lesson = page.as_mut().and_then(|p| {
                        p.lesson_heading(role, cmd, kind == "section" && star.is_empty())
                    });
                    let name = lesson.as_ref().map_or(cmd, |(name, _, _)| *name);
                    // Keep the color on the vertical list, before \section.
                    // It covers the number and separates adjacent \addvspace
                    // skips without putting any styling in the running title.
                    if let Some(ink @ [r, g, b]) = part.article_ink.filter(|_| cmd == "section") {
                        write!(
                            body,
                            "{{\\color[RGB]{{{r},{g},{b}}}\\{name}{star}{{{text}}}{label}"
                        )
                        .unwrap();
                        if !listed && heading_bookmark.is_none() {
                            section_prose(&mut spans, ink, index, body)?;
                        }
                        body.push_str("}\n");
                    } else {
                        writeln!(body, "\\{name}{star}{{{text}}}{label}").unwrap();
                    }
                    headings.bookmark(heading_bookmark.take(), &text, body)?;
                    if listed {
                        let entry = if data.is_empty() {
                            &text
                        } else {
                            &text::heading(data)?
                        };
                        writeln!(body, r"\addcontentsline{{toc}}{{{cmd}}}{{{entry}}}").unwrap();
                    }
                    if let Some((_, mark, wide)) = lesson {
                        body.push_str(&mark);
                        lesson_end = wide.then_some(body.len());
                    }
                    if cmd == "chapter"
                        && star == "*"
                        && page.as_ref().is_some_and(|p| p.class == Class::Book)
                        && !spans.iter().find(|s| s.kind != "whole").is_some_and(|s| {
                            s.kind == "statement-end"
                                && s.family == "layout"
                                && s.name.starts_with("page-titles ")
                        })
                    {
                        writeln!(body, r"\markboth{{{text}}}{{}}").unwrap();
                    }
                }
                // A TeX heading with an explicit claim number retains its
                // original lemma target and the normal statement terminator.
                "caption" if heading == Some("claim") && part.family == "lemma" => {
                    let page = page.as_ref().ok_or("claim without page settings")?;
                    page.claim(part, &mut spans, index, body)?;
                    opened.push("yuClaim".to_owned());
                    heading = None;
                }
                "runin-start" => {
                    let cmd = part.name;
                    if !matches!(
                        cmd,
                        "paragraph" | "paragraph*" | "subparagraph" | "subparagraph*"
                    ) {
                        return Err("invalid run-in heading".into());
                    }
                    let title = heading_text(&mut spans, index)?;
                    let (_, rest) = spans
                        .split_first()
                        .filter(|(s, _)| s.kind == "runin-end")
                        .ok_or("missing end of run-in heading")?;
                    spans = rest;
                    let short = structured::optional(&escape(data)?);
                    if cmd.ends_with('*') && !short.is_empty() {
                        return Err("short title on a starred paragraph".into());
                    }
                    writeln!(body, "\\{cmd}{short}{{{title}}}").unwrap();
                    headings.bookmark(heading_bookmark.take(), &title, body)?;
                    after_run_in = true;
                    if spans.is_empty() {
                        // A heading pending in LaTeX's \everypar would vanish at EOF.
                        body.push_str("\\leavevmode\n");
                    }
                }
                "step-heading" => {
                    let label = index.label(part.name, part.family, data)?;
                    let counter = statements.step_counter(part);
                    let caption = escape(data)?;
                    let text = part.colored(
                        format!(r"\textbf{{{caption}\csname the{counter}\endcsname}}"),
                        index,
                    );
                    write!(body, r"\noindent\refstepcounter{{{counter}}}{label}{text}").unwrap();
                }
                "heading" => {
                    let label = index.label(part.name, part.family, data)?;
                    let env = statements.environment(part);
                    opened.push(env.to_owned());
                    let text = take_text(&mut spans, index)?;
                    write!(body, "\\begin{{{env}}}{label}\n{}", text.trim_start()).unwrap();
                }
                "statement-end" => {
                    let env = opened.pop().ok_or("unmatched end of statement")?;
                    writeln!(body, "\n\\end{{{env}}}").unwrap();
                }
                "outline" | "auto-outline" => {
                    let named = part.family == "depth" && !part.name.is_empty();
                    if part.family == "depth" {
                        if (1..=3).contains(&part.level) {
                            writeln!(body, "\n\\setcounter{{tocdepth}}{{{}}}", part.level).unwrap();
                        } else if !named || part.level != 0 {
                            return Err("invalid table of contents depth".into());
                        }
                    }
                    *outline = true;
                    if named {
                        // This is a local title, independent of the language
                        // selected for the other class-provided captions.
                        writeln!(body, "\n\\begingroup\n\\renewcommand{{\\contentsname}}{{{}}}\n\\tableofcontents\n\\endgroup",
                            escape(part.name)?).unwrap();
                    } else {
                        body.push_str("\n\\tableofcontents\n");
                    }
                }
                "list-start" | "list-item" => {
                    let (depth, n) = data.split_once(' ').ok_or("invalid list item")?;
                    let depth = depth.parse::<usize>().map_err(|_| "invalid list depth")?;
                    if depth > lists.len() || depth >= 4 {
                        return Err("unsupported list depth".into());
                    }
                    let env = if n == "-" { "itemize" } else { "enumerate" };
                    // Only the first outer item carries list-start. Nested lists
                    // and changes of marker open an environment at their own depth.
                    if lists.is_empty() && kind != "list-start" {
                        return Err("unmatched list item".into());
                    }
                    let options = if let Some(page) = page.as_ref() {
                        article::lists::options(part, depth, page, in_proof)?
                    } else {
                        None
                    };
                    let new_group = if options.is_some() {
                        options != list_style
                    } else {
                        kind == "list-start"
                    };
                    if new_group || lists.get(depth) != Some(&env) {
                        close_lists(&mut lists, depth, body);
                        start_line(body);
                        write!(body, "\\begin{{{env}}}").unwrap();
                        if let Some(opts) = &options {
                            write!(body, "[{opts}]").unwrap();
                        }
                        body.push('\n');
                        if depth == 0 {
                            list_style = options.clone();
                        }
                        if n != "-" && options.is_none() {
                            let start = n.parse::<i32>().map_err(|_| "invalid list start")?;
                            let counter = ["enumi", "enumii", "enumiii", "enumiv"]
                                [lists.iter().filter(|x| **x == "enumerate").count()];
                            writeln!(
                                body,
                                "\\setcounter{{{counter}}}{{{}}}",
                                i64::from(start) - 1
                            )
                            .unwrap();
                        }
                        lists.push(env);
                    } else {
                        close_lists(&mut lists, depth + 1, body);
                    }
                    write_item(body, &mut spans, index, false)?;
                }
                "wide-start" if !wide => wide = true,
                "wide-end" if wide => wide = false,
                "whole" => (),
                "drawing" if page.is_some() && part.family == "layout" && part.name == "hrule" => {
                    body.push_str(&panels::hrule(data)?)
                }
                "drawing"
                    if part.family == "layout"
                        && part.name == "rule"
                        && let Some(rule) = page.as_mut().and_then(|p| {
                            // The drawing has its own invisible paragraph
                            // markers. Only visible content separates the
                            // heading's rule from a stand-alone rule.
                            let follows = lesson_end
                                .and_then(|at| body.get(at..))
                                .is_some_and(|s| s.trim().is_empty());
                            p.lecture_rule(data, follows)
                        }) =>
                {
                    lesson_end = None;
                    body.push_str(&rule);
                }
                "drawing" | "grid" | "sketch" | "graphic" => {
                    let flush_left = kind == "graphic" && std::mem::take(&mut noindent);
                    let panel = if kind == "graphic" {
                        use super::scene::graphic::Height;
                        let g = super::scene::graphic::Graphic::parse(data)?;
                        let width = if g.points > 0. {
                            format!("{}bp", g.points)
                        } else if g.percent == 100. {
                            r"\linewidth".to_owned()
                        } else {
                            format!(r"{}\linewidth", g.percent / 100.)
                        };
                        let height = match g.height {
                            Height::Points(0.) => String::new(),
                            Height::Points(n) => format!(",height={n}bp"),
                            Height::TextPercent(100.) => r",height=\textheight".into(),
                            Height::TextPercent(n) => format!(r",height={}\textheight", n / 100.),
                        };
                        format!(
                            r"\includegraphics[width={width}{height},keepaspectratio]{{{}}}",
                            g.name
                        )
                    } else if matches!(kind, "drawing" | "sketch")
                        && let Some(unit) = page
                            .as_ref()
                            .and_then(|page| page.drawing_unit())
                            .or_else(|| structure.ams.as_ref().map(|ams| f64::from(ams.size)))
                    {
                        panels::render_article(kind, data, unit)?
                    } else {
                        panels::render(kind, data)?
                    };
                    if let [p, c, rest @ ..] = spans
                        && p.kind == "paragraph"
                        && c.kind == "numbered-caption"
                    {
                        spans = rest;
                        let env = match c.family {
                            "figure" => "figure",
                            "table" => "table",
                            _ => return Err("unknown float kind".into()),
                        };
                        index.section_captions.insert(env);
                        let star = if wide { "*" } else { "" };
                        let text = take_text(&mut spans, index)?;
                        let label = index.label(c.name, env, &c.text)?;
                        writeln!(body,"\n\\begin{{{env}{star}}}[htbp]\n\\centering\n{panel}\n\\caption{{{}}}{label}\n\\end{{{env}{star}}}",text.trim()).unwrap();
                    } else if flush_left {
                        // A single newline would put the box after the last
                        // word, ignoring \noindent in horizontal mode.
                        start_line(body);
                        writeln!(body, "\n\\noindent{panel}\n").unwrap()
                    } else if groups::active(&groups).is_some() {
                        writeln!(body, "{panel}").unwrap()
                    } else {
                        writeln!(body, "\n\\begin{{center}}\n{panel}\n\\end{{center}}").unwrap()
                    }
                }
                "display" => {
                    start_line(body);
                    let qed = (page.is_some() || in_proof)
                        && spans.first().is_some_and(|end| {
                            end.kind == "statement-end"
                                && end.family == "layout"
                                && end.name.starts_with("qed-line ")
                        });
                    // Size must be set before entering math, and a final
                    // proof mark has to inherit the display's ink.
                    let size = part.article_size;
                    let mut ink = part.article_ink;
                    let tex = if ink.is_some() && size.is_none() && !qed {
                        display::render_with_ink(data, index, false, &mut ink)?
                    } else {
                        display::render(data, index)?
                    };
                    if size.is_some() || ink.is_some() {
                        body.push_str("\\begingroup");
                    }
                    if let Some(n) = size {
                        if let Some(command) = article::size_command(n) {
                            writeln!(body, "\\{command}").unwrap();
                        } else {
                            writeln!(body, "\\fontsize{{{n}bp}}{{\\baselineskip}}\\selectfont")
                                .unwrap();
                        }
                    }
                    if let Some([r, g, b]) = ink {
                        writeln!(body, "\\color[RGB]{{{r},{g},{b}}}").unwrap();
                    }
                    // Let amsthm place the mark on the equation line, including
                    // when a tag already occupies the right margin.
                    if qed
                        && (tex.starts_with(r"\begin{equation}")
                            || tex.starts_with(r"\begin{equation*}"))
                        && let Some(pos) = tex.rfind("\n\\end{")
                    {
                        let (start, finish) = tex.split_at(pos);
                        if in_proof && !environments.is_empty() {
                            writeln!(body, "{start}\\qedhere{finish}").unwrap();
                        } else {
                            writeln!(body, "\\pushQED{{\\qed}}{start}\\qedhere{finish}\\popQED")
                                .unwrap();
                        }
                        spans = &spans[1..];
                    } else {
                        writeln!(body, "{tex}").unwrap();
                    }
                    if size.is_some() || ink.is_some() {
                        body.push_str("\\endgroup\n");
                    }
                }
                "work-bysame" if !*catalogue => {
                    if structure.ams.is_some() {
                        writeln!(body, "\n\\renewcommand{{\\bysame}}{{{}}}", escape(data)?)
                            .unwrap();
                    }
                }
                "catalogue" if !*catalogue => {
                    *catalogue = true;
                    if structure.ams.is_some() && data == "amsplain" {
                        body.push_str("\n\\bibliographystyle{amsplain}");
                    }
                    body.push_str("\n\\YumarkBibliography{}\n");
                }
                "work" if *catalogue => {
                    let mut fields = data.splitn(3, '\t');
                    let name = fields.next().unwrap();
                    let text = fields.nth(1).ok_or("invalid bibliography record")?;
                    let encoded = if part.family == "formatted" {
                        let end = spans
                            .iter()
                            .position(|p| p.kind == "end-work")
                            .ok_or("missing end-work")?;
                        let runs = &spans[..end];
                        spans = &spans[end + 1..];
                        if runs.is_empty()
                            || runs.iter().any(|p| {
                                !matches!(p.kind, "inline" | "text" | "work-credit")
                                    && !(p.kind == "glue" && p.text == "newblock")
                            })
                        {
                            return Err("invalid bibliography run".into());
                        }
                        // An unsupported spelling in an unused record must
                        // not block export. Propagate its error if cited.
                        work_text(runs, index, structure.ams.is_some())
                    } else {
                        escape(text).map(Entry::from)
                    };
                    if index.books.insert(name.into(), encoded).is_some() {
                        return Err(format!("duplicate bibliography key {name}"));
                    }
                    index.work_order.push(name.into());
                    if !part.name.is_empty() {
                        index
                            .sort
                            .insert(name.into(), super::bibliography::sort_field(part.name));
                    }
                }
                _ => {
                    let mut encoded = inline_run(part, &mut spans, index, None)?
                        .ok_or_else(|| format!("unsupported manuscript element {kind}"))?;
                    if part.kind == "text"
                        && spans.first().is_none_or(|p| p.kind == "paragraph")
                        && let Some(page) = page.as_ref().filter(|p| p.jsclasses())
                    {
                        page.protect_last_letter(body, &mut encoded);
                    }
                    push_inline(body, part, spans, &encoded, index);
                }
            }
        }
        if in_algorithm {
            return Err("unclosed algorithm".into());
        }
        if columns.is_some() {
            return Err("unclosed columns".into());
        }
        minipages.finish()?;
        if heading_bookmark.is_some() {
            return Err("missing bookmarked heading".into());
        }
        if local_heading.is_some() {
            return Err("missing local heading".into());
        }
        if !callouts.is_empty() {
            return Err("unclosed callout".into());
        }
        if !groups.is_empty() {
            return Err("unclosed paragraph group".into());
        }
        if !environments.is_empty() || abstract_start.is_some() {
            return Err("unclosed article environment".into());
        }
        if !opened.is_empty() {
            return Err("missing end of statement".into());
        }
        if wide {
            return Err("missing end of wide panel".into());
        }
        if !sequences.is_empty() {
            return Err("missing list end".into());
        }
        close_lists(&mut lists, 0, body);
        if interlude {
            body.push_str("\n\\endgroup\n");
        }
        // A counter owner may first occur after the appendix boundary.
        for at in short_appendices.into_iter().rev() {
            body.insert_str(at, &structure.short_appendix());
        }
        Ok(())
    }

    fn finish(
        self,
        slides: Option<beamer::Layout>,
        links: Option<super::scene::references::LinkColors>,
    ) -> Tex {
        if !self.catalogue && !self.index.citations.is_empty() {
            return Err("citation without bibliography".into());
        }
        let body = self
            .body
            .replace(r"\YumarkBibliography{}", &self.index.bibliography()?);
        let mut document = self.before_title;
        if let Some(ams) = &self.structure.ams {
            ams.front(&self.front, &mut document);
        } else if !self.title.is_empty() || !self.authors.is_empty() || !self.date.is_empty() {
            writeln!(
                document,
                "\\title{{{}}}\n\\author{{{}}}\n\\date{{{}}}",
                self.title,
                self.authors.join(" \\and "),
                self.date
            )
            .unwrap();
            document.push_str(&self.title_abstract);
            if let Some(page) = &self.page {
                page.maketitle(&mut document);
            } else {
                document.push_str("\\maketitle\n");
            }
        } else {
            document.push_str(&self.title_abstract);
        }
        if self.structure.ams.is_none() && slides.is_none() {
            document.push_str(&self.front);
        }
        document.push_str(&body);
        let text = || {
            document
                .chars()
                .chain(self.front.chars())
                .chain(self.statements.titles())
                .chain(self.structure.titles())
        };
        let ja = text()
            .chain(self.page.iter().flat_map(|p| p.geometry.chars())).any(
            |c| matches!(c,'\u{3000}'..='\u{30ff}'|'\u{3400}'..='\u{9fff}'|'\u{ff00}'..='\u{ffef}'),
        );
        let (design, geometry, scale, emergency) = match &self.page {
            Some(page) => (
                page.design,
                page.geometry.as_str(),
                format!("Scale={:.6},", page.cjk),
                page.emergency
                    .or_else(|| page.article_font.map(|_| 0.))
                    .map_or_else(|| ".25\\textwidth".to_string(), |n| format!("{n}em")),
            ),
            None => match &self.grid {
                Some((size, geometry)) => {
                    (*size, geometry.as_str(), String::new(), "2em".to_string())
                }
                None => (10, "", String::new(), "2em".to_string()),
            },
        };
        let class = self.page.as_ref().map_or(Class::Article, |p| p.class);
        let options = self.page.as_ref().map_or("", |p| p.options.as_str());
        let scope = if class == Class::Article {
            "section"
        } else {
            "chapter"
        };
        let js = self.page.as_ref().is_some_and(ArticlePage::jsclasses);
        let xe = self.page.as_ref().is_some_and(ArticlePage::xearticle);
        let ptex = self.structure.ams.as_ref().and_then(|a| a.japanese);
        let ptex_article = self.page.as_ref().is_some_and(|p| p.ptex_article);
        let mut fonts = if let Some(ams) = self
            .structure
            .ams
            .as_ref()
            .filter(|_| ptex.is_some() || !ja)
        {
            ams.pdftex_fonts(text(), self.index.t1_literal)
        } else if ja && !ptex_article {
            let mut face = format!(
                r"\setCJKmainfont[{scale}BoldFont=HaranoAjiGothic-Medium.otf,ItalicFont=HaranoAjiMincho-Regular.otf,BoldItalicFont=HaranoAjiGothic-Medium.otf]{{HaranoAjiMincho-Regular.otf}}"
            );
            if self.page.as_ref().is_some_and(|p| p.ipaex) {
                face = format!(
                    r"\IfFontExistsTF{{IPAexMincho}}{{\setCJKmainfont{{IPAexMincho}}[AutoFakeBold=3,ItalicFont=IPAexMincho,BoldItalicFont=IPAexMincho,BoldItalicFeatures={{FakeBold=3}}]}}%
{{{face}}}"
                );
            }
            if js {
                face.push_str(
                    "\n\\xeCJKsetup{CJKecglue={\\hskip .25em plus .15em minus .06em\\relax},CJKglue={\\hskip 0pt plus .1em minus .01em\\relax}}",
                );
                if !self.page.as_ref().is_some_and(|p| p.ipaex) {
                    write!(face,"\n\\setCJKsansfont[{scale}BoldFont=HaranoAjiGothic-Medium.otf]{{HaranoAjiGothic-Medium.otf}}").unwrap();
                }
            }
            format!("\\usepackage{{xeCJK}}\n{face}")
        } else if xe {
            r"\usepackage{fontspec}".to_owned()
        } else if let Some(lmodern) = self.page.as_ref().and_then(|p| p.article_font) {
            structured::fonts::TextFonts {
                lmodern,
                amsart: false,
            }
            .preamble(text(), self.index.t1_literal)
        } else {
            r"\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}"
                .to_owned()
        };
        if ja && self.structure.ams.is_none() && self.page.as_ref().is_none_or(|p| !p.english) {
            fonts.push_str(
                r"
\providecommand{\abstractname}{}
\renewcommand{\abstractname}{概要}
\renewcommand{\contentsname}{目次}
\renewcommand{\figurename}{図}
\renewcommand{\tablename}{表}
\providecommand{\refname}{}
\renewcommand{\refname}{参考文献}",
            );
        }
        let engine = if let Some(mode) = ptex {
            mode.engine()
        } else if ptex_article {
            "uplatex"
        } else if ja || xe {
            "xelatex"
        } else {
            "pdflatex"
        };
        let mut out = if let Some(layout) = slides {
            let mut out = beamer::preamble(ja, engine, layout, &self.body);
            if let Some(style) = self.index.beamer_cites {
                out.push_str(style.preamble());
            }
            out
        } else if let Some(ams) = &self.structure.ams {
            ams.preamble(engine, &fonts, &document)
        } else if let Some(out) = self
            .page
            .as_ref()
            .and_then(|p| p.native_preamble(&document, text(), self.index.t1_literal))
        {
            out
        } else {
            format!(
                r"% !TeX program = {engine}
\documentclass[{stock}{design}pt{options}]{{{class_name}}}
{geometry}{fonts}
\usepackage{{amsmath,amsthm,amssymb,mathtools,bm}}
\usepackage{{graphicx,tikz,booktabs}}
{optics}{page_fonts}\usepackage[hidelinks]{{hyperref}}
{bookmarks}{counters}\emergencystretch={emergency}
",
                bookmarks = if ptex_article {
                    "\\usepackage{pxjahyper}\n"
                } else {
                    ""
                },
                stock = self.page.as_ref().map_or("a4paper,", |p| p.stock),
                optics = self
                    .page
                    .as_ref()
                    .filter(|p| p.article_font.is_some())
                    .map_or("", |p| structured::microtype_package(p.microtype)),
                page_fonts = self
                    .page
                    .as_ref()
                    .filter(|p| p.jsclasses() || document.contains(r"\begin{yuClaim}"))
                    .map(|p| p.heading_fonts(ja, &document))
                    .unwrap_or_default(),
                class_name = class.name(),
                counters =
                    class.preamble(ja, self.page.as_ref(), self.structure.document_equations),
            )
        };
        let uses = |cmd: &str| document.contains(cmd) || self.front.contains(cmd);
        // amssymb loads amsfonts for other glyphs as well. Restore the
        // kernel's two accents without taking those glyphs away.
        if self.structure.cm_accents {
            for (name, slot) in [("widehat", "62"), ("widetilde", "65")] {
                if uses(&format!("\\{name}{{")) {
                    writeln!(
                        out,
                        r#"\DeclareMathAccent{{\{name}}}{{\mathord}}{{largesymbols}}{{"{slot}}}"#,
                    )
                    .unwrap();
                }
            }
        }
        let paired_matrix = uses("smallmatrix}")
            && [
                r"\begin{psmallmatrix}",
                r"\begin{bsmallmatrix}",
                r"\begin{Bsmallmatrix}",
                r"\begin{vsmallmatrix}",
                r"\begin{Vsmallmatrix}",
            ]
            .into_iter()
            .any(uses);
        // The picture-only Beamer preamble loads just amsmath and amssymb.
        if slides.is_some() && paired_matrix && !out.contains("mathtools") {
            out.push_str("\\usepackage{mathtools}\n");
        }
        // Some symbols need mathtools even in an AMS paper that uses
        // the original LaTeX braces. The package saves both definitions.
        if slides.is_none()
            && !self.structure.ams.as_ref().is_some_and(|a| a.mathtools)
            && let Some(i) = out.find(",mathtools,bm}")
        {
            if !out.contains(r"\newtagform")
                && !paired_matrix
                && ![r"\coloneqq", r"\eqqcolon", r"\xmapsto"]
                    .into_iter()
                    .any(uses)
            {
                out.replace_range(i..i + ",mathtools".len(), "");
            } else if self.structure.ams.is_some()
                && (uses(r"\underbrace{") || uses(r"\overbrace{"))
            {
                out.push_str(
                    "\\let\\underbrace\\LaTeXunderbrace\n\\let\\overbrace\\LaTeXoverbrace\n",
                );
            }
        }
        if slides.is_none() && self.structure.ams.is_none() {
            if self.statements.needs_counter() {
                writeln!(
                    out,
                    r"\newcounter{{yuStatements}}[{scope}]
\renewcommand{{\theyuStatements}}{{\the{scope}.\arabic{{yuStatements}}}}"
                )
                .unwrap();
            }
            // Run-in titles follow the class default. Raising this for
            // every article made an ordinary \paragraph print as 1.0.0.1.
            let depth = self.structure.numbered_depth;
            if !js && depth > if class == Class::Article { 3 } else { 2 } {
                writeln!(out, r"\setcounter{{secnumdepth}}{{{depth}}}").unwrap();
            }
        }
        // AMS and jsclasses follow url.sty as loaded by hyperref.
        // xurl adds stretch between letters on the line,
        // even in a short identifier that never needs a discretionary.
        if self.structure.ams.as_ref().is_some_and(|a| a.xurl) {
            out.push_str("\\usepackage{xurl}\n");
        } else if self.structure.ams.is_none()
            && !self.page.as_ref().is_some_and(ArticlePage::is_native)
            && document.contains(r"\nolinkurl{")
        {
            out.push_str("\\IfFileExists{xurl.sty}{\\usepackage{xurl}}{}\n");
        }
        if document.contains(r"\begin{multicols}") {
            out.push_str("\\usepackage{multicol}\n");
        }
        if document.contains(r"\begin{algorithm}") {
            out.push_str("\\usepackage{algorithm,algpseudocode}\n");
        }
        if document.contains(r"\begin{tcolorbox}") {
            out.push_str("\\usepackage{tcolorbox}\n\\tcbuselibrary{skins,breakable}\n");
        }
        if [r"\uline{", r"\uuline{", r"\uwave{", r"\sout{"]
            .iter()
            .any(|name| document.contains(name))
        {
            out.push_str("\\usepackage[normalem]{ulem}\n");
        }
        if ja && js && slides.is_none() {
            // Japanese text next to a long inline formula has little glue.
            // Permit a looser line at an ordinary break before XeTeX tries
            // emergency stretch. Never resize the characters or the formula.
            out.push_str("\\tolerance=1000\n");
        }
        let list_options = document.contains(r"\begin{enumerate}[")
            || document.contains(r"\begin{itemize}[")
            || document.contains(r"\begin{description}[");
        if let Some(page) = &self.page {
            page.spacing(&mut out);
            if document.contains(r"\begin{yuClaim}") {
                page.declare_claim(&mut out);
            }
            let descriptions = document.contains(r"\begin{description}");
            // Loading enumitem for a plain native list overrides the
            // class's description label spacing, even without options.
            if list_options
                || page.jsclasses()
                    && (document.contains(r"\begin{itemize}")
                        || document.contains(r"\begin{enumerate}")
                        || descriptions)
            {
                page.lists(&mut out, descriptions);
            }
        } else if list_options {
            out.push_str("\\usepackage{enumitem}\n");
        }
        if self.structure.counter_aliases() {
            out.push_str("\\usepackage{aliascnt}\n");
        }
        if self.index.clever {
            self.structure.cleveref(&mut out, &self.index.names)?;
        }
        self.statements.declare(&mut out, class)?;
        self.structure
            .declare(&mut out, class, self.page.as_ref())?;
        // bm replaces amsmath's \boldsymbol, which can change the size
        // of a surrounding \left...\right pair. It also changes the
        // initial \@tempcnta used by amsart captions in [H] floats.
        // The math writer always braces the argument. \bmod is unrelated.
        if slides.is_none()
            && !uses(r"\bm{")
            && !out.contains(r"\bm{")
            && let Some(i) = out.find(",bm}")
        {
            out.replace_range(i..i + ",bm".len(), "");
        }
        // An unused TikZ also loads xcolor. Its colour restoration
        // after a label splits dvipdfmx text runs and changes rounding.
        // Check generated heading and tag definitions as well as the body.
        if self.page.as_ref().is_some_and(ArticlePage::is_native)
            && ![
                r"\begin{tikzpicture}",
                r"\tikz",
                r"\usetikzlibrary",
                r"\color",
                r"\textcolor",
                r"\definecolor",
                r"\fcolorbox",
            ]
            .iter()
            .any(|marker| uses(marker) || out.contains(marker))
            && let Some(i) = out.find(r"\usepackage{graphicx,tikz,booktabs}")
        {
            let start = i + r"\usepackage{graphicx".len();
            out.replace_range(start..start + ",tikz".len(), "");
        }
        // The table writer budgets one stroke width per vertical rule,
        // including its explicit half-stroke corrections. Plain LaTeX
        // tabular overlaps this width with the gutters.
        if self.index.table_array
            || document.contains(r"\setlength{\tabcolsep}{0pt}")
            || document.contains(r"\arraybackslash")
            || document
                .lines()
                .any(|s| s.trim_start().starts_with(r"\begin{tabular}{") && s.contains('|'))
        {
            out.push_str("\\usepackage{array}\n");
        }
        if self.headings.needs_space()
            || document.contains(r"\needspace{")
            || document.contains(r"\Needspace")
        {
            out.push_str("\\usepackage{needspace}\n");
        }
        self.headings.declare(&mut out);
        self.index_rows.declare(&mut out);
        if document.contains(r"\inferrule*") {
            out.push_str("\\usepackage{mathpartir}\n");
        }
        if document.contains(r"\begin{longtable}") {
            out.push_str("\\usepackage{longtable}\n");
        }
        if document.contains(r"\begin{tabularx}") {
            out.push_str("\\usepackage{tabularx}\n");
        }
        if document.contains("\\begin{tikzpicture}[x=1bp,y=-1bp") {
            out.push_str(
                "\\usetikzlibrary{arrows.meta,decorations.pathreplacing,decorations.pathmorphing,matrix,positioning}\n",
            );
        }
        if self.index.here_float {
            // hyperref patches float's [H] caption anchor when it is
            // loaded. Reversing the order emits two destinations per float.
            let at = out
                .find(r"\usepackage[hidelinks]{hyperref}")
                .unwrap_or(out.len());
            out.insert_str(at, "\\usepackage{float}\n");
        }
        // The caption package supplies both starred forms and captionof.
        // Its caption renderer owns the separator on mixed numbered pages.
        let caption_package = self.index.caption_package
            || self.index.listing_names.caption_package && self.page.is_some();
        if caption_package {
            out.push_str("\\usepackage{caption}\n");
            if js {
                out.push_str("\\captionsetup{font=small,labelsep=quad}\n");
            }
        } else if document.contains("\\captionof{") {
            out.push_str("\\usepackage{capt-of}\n");
        }
        if !caption_package
            && (document.contains("\\captionof{") || document.contains("\\caption{"))
        {
            if let Some(page) = self.page.as_ref().filter(|p| p.jsclasses()) {
                // jsclasses captions use a 9/13 design and a full CJK cell
                // after the number. Scale from the actual body font.
                let size = 0.9 * page.em;
                let gap = size as f64 * page.cjk;
                let above = 0.5 * page.em;
                let pitch = 1.3 * page.em;
                writeln!(
                    out,
                    r"\makeatletter
\long\def\@makecaption#1#2{{\begingroup
  \centering\linespread{{1}}\fontsize{{{size:.5}bp}}{{{pitch:.5}bp}}\selectfont
  \vskip{above:.5}bp #1\hspace{{{gap:.5}bp}}#2\par\vskip{above:.5}bp
\endgroup}}
\makeatother"
                )
                .unwrap();
            }
        }
        if self
            .page
            .as_ref()
            .is_some_and(ArticlePage::standard_article)
        {
            // article.cls counts figures and tables across the document.
            // Only a section-numbered panel needs a counter declaration.
            for env in self
                .index
                .section_captions
                .difference(&self.index.document_captions)
            {
                writeln!(out, r"\counterwithin{{{env}}}{{section}}").unwrap();
            }
        } else if self.structure.ams.is_none() {
            for env in &self.index.document_captions {
                writeln!(out, r"\counterwithout{{{env}}}{{{scope}}}").unwrap();
            }
        }
        if document.contains("\\stackon[") {
            out.push_str("\\usepackage{stackengine}\n");
        }
        if document.contains("\\cancel{") {
            out.push_str("\\usepackage{cancel}\n");
        }
        if document.contains("\\mathscr{") {
            out.push_str("\\usepackage{mathrsfs}\n");
        }
        if !self.index.listings.is_empty() || document.contains(r"\refstepcounter{lstlisting}") {
            out.push_str(listing::PREAMBLE);
            self.index.listing_names.declare(&mut out);
        }
        if let Some(links) = links {
            link_colors::setup(&mut out, links, slides.is_some(), self.outline);
        } else if self.outline && slides.is_none() {
            // Native outlines link the title and the printed page number.
            out.push_str("\\hypersetup{linktoc=all}\n");
        }
        self.index.alias_preamble(&mut out);
        self.index.external_labels(&mut out);
        if slides.is_some() && !self.front.is_empty() {
            out.push_str(&self.index.resolve(&self.front, ja)?);
        }
        out.push_str("\\begin{document}\n");
        indent::document(&mut out, &self.index.resolve(&document, ja)?);
        out.push_str("\n\\end{document}\n");
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn article_span_size_and_ink_stay_inside_their_scopes() {
        let spans = parse(concat!(
            "font-size 0 \n\n|8.5 11\narticle-ink 0 \n\n|0 0 128\n",
            "text 1 \n\n|note\nend-font-size 0 \n\n|\ntext 1 \n\n|body\n"
        ))
        .unwrap();
        assert_eq!(spans.len(), 2);
        assert_eq!(spans[0].article_ink, Some([0, 0, 128]));
        assert_eq!(spans[0].points.unwrap().size, 8.5);
        assert!(spans[1].article_ink.is_none() && spans[1].points.is_none());
        assert!(parse("article-ink 0 \n\n|0 256 0").is_err());
        assert!(parse("font-size 0 \n\n|9 0").is_err());
        assert!(parse("end-font-size 0 \n\n|").is_err());
    }

    #[test]
    fn a_color_run_keeps_inline_math_and_stops_at_changes_in_ink_and_links() {
        let out = export(concat!(
            "amsart 0 \n\n|10 letter 0 document left\nparagraph 1 \n\n|\n",
            "article-ink 0 \n\n|0 0 255\ntext 1 \n\n|For \n",
            "article-ink 0 \n\n|0 0 255\ninline 1 \n\n|<mi>x</mi>\n",
            "article-ink 0 \n\n|0 0 255\ntext 1 \n\n| take \n",
            "article-ink 0 \n\n|0 0 255\ntext 1 web-url\nhttps://example.org\n|this\n",
            "article-ink 0 \n\n|255 0 0\ntext 1 \n\n| one\n",
            "text 1 \n\n|.\n"
        ))
        .unwrap();
        assert!(
            out.contains(r"\textcolor[RGB]{0,0,255}{For $ x $ take }"),
            "{out}"
        );
        assert!(
            out.contains(r"\textcolor[RGB]{0,0,255}{\href{https://example.org}{this}}"),
            "{out}"
        );
        assert!(out.contains(r"\textcolor[RGB]{255,0,0}{ one}."), "{out}");
        assert_eq!(out.matches(r"\textcolor").count(), 3);
    }

    #[test]
    fn cleveref_ink_resumes_after_an_inner_colour_and_preserves_link_options() {
        let input = concat!(
            "amsart 0 \n\n|10 letter 0 document left\n",
            "statement-end 1 layout\nlink-colors 112233 445566 778899 all\n|\n",
            "division 1 section\na\n|First\ndivision 1 section\nb\n|Second\n",
            "paragraph 1 \n\n|\n",
            "article-ink 0 \n\n|0 0 255\ntext 1 \n\n|See \n",
            "article-ink 0 \n\n|0 0 255\nauto-ref 1 cref\n\n|a,b\n",
            "article-ink 0 \n\n|0 0 255\ntext 1 \n\n| and \n",
            "article-ink 0 \n\n|255 0 0\nauto-ref 1 Cref\n\n|b\n",
            "article-ink 0 \n\n|0 0 255\ntext 1 \n\n| here\n",
            "text 1 \n\n|.\n"
        );
        let out = export(input).unwrap();
        assert!(
            out.contains(r"\definecolor{DocumentLink}{HTML}{112233}"),
            "{out}"
        );
        assert!(out.contains(r"linkcolor=DocumentLink"), "{out}");
        assert!(
            out.contains(concat!(
                r"\textcolor[RGB]{0,0,255}{See \cref{a,b} and }",
                r"\textcolor[RGB]{255,0,0}{\Cref{b}}",
                r"\textcolor[RGB]{0,0,255}{ here}."
            )),
            "{out}"
        );
    }

    #[test]
    fn footnote_structure_is_preserved_and_marks_are_numeric() {
        let first = "paragraph 1 \n\n|\ntext 1 \n\n|Text.\nfootnote-start 1 \n\n|";
        let end = "text 1 \n\n|Note & comment\nfootnote-end 1 \n\n|\ntext 1 \n\n|After.\n";
        for (mark, opt) in [("7", "[7]"), ("", "")] {
            let out = export(&format!("{first}{mark}\n{end}")).unwrap();
            assert!(
                out.contains(&format!(r"Text.\footnote{opt}{{Note \& comment}}After.")),
                "{out}"
            );
        }
        for bad in [
            "0\n",
            "a]\n",
            "1\nfootnote-start 1 \n\n|7\n",
            "1\nparagraph 1 \n\n|\n",
        ] {
            assert!(export(&format!("{first}{bad}{end}")).is_err(), "{bad}");
        }
        assert!(export(&format!("{first}1\ntext 1 \n\n|Open\n")).is_err());
    }

    #[test]
    fn reused_numbers_have_unique_destinations_and_only_known_counters() {
        let data = concat!(
            "statement-end 1 set-counter\nsection\n|-1\n",
            "statement-end 1 add-counter\nsubsection\n|2\n",
            "statement-end 0 layout\nbookmark 0 Notes & examples\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Text.\n",
        );
        let out = export(data).unwrap();
        assert!(out.contains(r"\hypersetup{hypertexnames=false}"), "{out}");
        assert!(out.contains(r"\setcounter{section}{-1}"), "{out}");
        assert!(out.contains(r"\addtocounter{subsection}{2}"), "{out}");
        assert!(
            out.contains(r"\pdfbookmark[0]{Notes \& examples}{heading-1}"),
            "{out}"
        );
        for bad in ["section{}", "custom", "section\\relax"] {
            assert!(export(&data.replacen("section", bad, 1)).is_err());
        }
        assert!(export(&data.replace("|-1", "|2}")).is_err());
        assert!(export(&data.replace("Notes & examples", "  ")).is_err());
    }

    #[test]
    fn a_break_immediately_after_a_theorem_title_starts_a_line() {
        let data = concat!(
            "theorem-start 1 texsec-proposition\np\n|Proposition\n",
            "theorem-info 1 plain\n\n|Long title\nparagraph 1 \n\n|\n",
            "line-break 1 \n\n|\ntext 1 \n\n|Suppose\n",
            "theorem-end 1 \n\n|\n"
        );
        let doc = export(data).unwrap();
        assert!(doc.contains(r"\begin{proposition}[Long title]"), "{doc}");
        assert!(doc.contains("\\leavevmode\\newline\n"), "{doc}");
        assert_eq!(doc.matches(r"\leavevmode").count(), 1, "{doc}");
    }

    #[test]
    fn ams_front_matter_keeps_centered_lines_and_bracketed_text() {
        let doc = export(concat!(
            "amsart 0 \n\n|11 letter 0 document left\n",
            "paragraph 1 title\nNotes\n|front\ntext 1 \n\n|Notes\n",
            "line-break 1 \n\n|\ntext 1 \n\n|[expanded]\n",
            "paragraph 1 author\n\n|front\ntext 1 \n\n|Alex\n",
            "line-break 1 \n\n|\ntext 1 \n\n|*Institute\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|First\n",
            "line-break 1 \n\n|\ntext 1 \n\n|Last\n",
        ))
        .unwrap();
        assert!(
            doc.contains("\\title[Notes]{Notes\\\\\n  {}[expanded]}"),
            "{doc}"
        );
        assert!(doc.contains("\\author{Alex\\\\\n  {}*Institute}"), "{doc}");
        assert!(doc.contains("First\\newline\nLast"), "{doc}");
    }

    #[test]
    fn original_wide_accents_restore_only_the_used_kernel_commands() {
        let print = |settings: &str, mark: &str| {
            export(&format!(
                "amsart 0 \n\n|10 letter 0 document left\n{settings}paragraph 1 \n\n|\ninline 1 \n\n|<mover accent='true'><mi>x</mi><mo class='wide' stretchy='true'>{mark}</mo></mover>\n"
            ))
            .unwrap()
        };
        for (mark, name, slot) in [("\u{302}", "widehat", "62"), ("\u{303}", "widetilde", "65")] {
            let plain = print("cm-accents 0 \n\n|\n", mark);
            assert!(
                plain.contains(&format!(
                    r#"\DeclareMathAccent{{\{name}}}{{\mathord}}{{largesymbols}}{{"{slot}}}"#
                )),
                "{plain}"
            );
            assert_eq!(plain.matches(r"\DeclareMathAccent").count(), 1);
            assert!(!print("", mark).contains(r"\DeclareMathAccent"));
        }
    }

    #[test]
    fn paired_smallmatrix_environments_load_mathtools_and_keep_scripts_on_the_closing_atom() {
        let print = |xml: &str| {
            export(&format!(
                "amsart 0 \n\n|10 letter 0 document left\nparagraph 1 \n\n|\ninline 1 \n\n|{xml}\n"
            ))
            .unwrap()
        };
        let table = "<mtable data-smallmatrix='true'><mtr><mtd><mi>a</mi></mtd></mtr></mtable>";
        let fence = |c| format!("<mo fence='true' stretchy='true'>{c}</mo>");
        for (left, right, name) in [
            ('(', ')', "psmallmatrix"),
            ('[', ']', "bsmallmatrix"),
            ('{', '}', "Bsmallmatrix"),
            ('|', '|', "vsmallmatrix"),
            ('‖', '‖', "Vsmallmatrix"),
        ] {
            let pair = format!(
                "<mrow class='paired'><mrow>{}{table}{}</mrow></mrow>",
                fence(left),
                fence(right)
            );
            let doc = print(&format!(
                "<mo form='prefix'>sin</mo><msub>{pair}<mi>x</mi></msub><mi>A</mi>"
            ));
            assert!(doc.contains(r"\usepackage{amssymb,mathtools}"), "{doc}");
            let tex = format!(r"\sin \begin{{{name}}}{{a}}\end{{{name}}}_{{x}} A");
            assert!(doc.contains(&tex), "{doc}");
        }
        let lr = print(&format!(
            "<mrow>{}<mrow>{table}</mrow>{}</mrow>",
            fence('('),
            fence(')')
        ));
        assert!(!lr.contains("mathtools"), "{lr}");
        assert!(
            lr.contains(r"\left(\begin{smallmatrix}{a}\end{smallmatrix}\right)"),
            "{lr}"
        );
    }

    #[test]
    fn ams_definition_symbols_do_not_change_the_selected_braces() {
        let body = concat!(
            "paragraph 1 \n\n|\ninline 1 \n\n|<mi>p</mi><mo>≔</mo>",
            "<munder accentunder='true'><mi>x</mi><mo class='brace' stretchy='true'>⏟</mo></munder>\n",
        );
        let print = |opt: &str, body: &str| {
            export(&format!(
                "amsart 0 \n\n|10 letter 0 document left 12 12 false false 2{opt}\n{body}"
            ))
            .unwrap()
        };
        for option in ["", " mathtools"] {
            let doc = print(option, body);
            assert!(doc.contains(r"\usepackage{amssymb,mathtools}"), "{doc}");
            assert!(doc.contains(r"p \coloneqq \underbrace{x}"), "{doc}");
            for cmd in ["underbrace", "overbrace"] {
                assert_eq!(
                    doc.contains(&format!(r"\let\{cmd}\LaTeX{cmd}")),
                    option.is_empty(),
                    "{doc}"
                );
            }
        }
        let simple = print("", &body.replace("<mo>≔</mo>", "<mo>=</mo>"));
        assert!(
            !simple.contains("mathtools") && !simple.contains("LaTeXunderbrace"),
            "{simple}"
        );
    }

    #[test]
    fn ams_center_ends_before_normal_prose() {
        let doc = export(concat!(
            "amsart 0 \n\n|11 letter 0 document left\n",
            "paragraph 1 layout\ncenter\n|\ntext 1 \n\n|First\n",
            "line-break 1 \n\n|\ntext 1 \n\n|[expanded]\n",
            "paragraph 1 layout\ncenter\n|\ntext 1 \n\n|Second\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Outside\n",
        ))
        .unwrap();
        assert_eq!(doc.matches(r"\begin{center}").count(), 1, "{doc}");
        let (inside, tail) = doc.split_once(r"\end{center}").unwrap();
        assert!(
            inside.ends_with("\n  First\\\\\n  {}[expanded]\\par\n  Second\n"),
            "{doc}"
        );
        assert!(tail.trim_start().starts_with("Outside"), "{doc}");
    }

    #[test]
    fn explicit_text_lines_stay_in_one_paragraph() {
        let data = concat!(
            "paragraph 1 \n\n|\ntext 1 \n\n|First\n",
            "line-break 1 \n\n|\ntext 1 \n\n|次の行\n",
            "line-break 1 \n\n|\ntext 1 \n\n|[by hand]\n",
        );
        let doc = export(data).unwrap();
        assert!(
            doc.contains("First\\newline\n次の行\\newline\n[by hand]"),
            "{doc}"
        );
    }

    #[test]
    fn ordinary_text_cannot_emit_control_sequences_or_labels() {
        let out =
            export("paragraph 1 \n\n|\ntext 1 \n\n|a & b\n|\\input{secret} 5% ^ ~ # _\n").unwrap();
        assert!(!out.contains(r"\input{secret}"));
        assert!(out.contains(r"a \& b \textbackslash{}input\{secret\} 5\%"));
        assert!(!key("a}b").contains('}'));
        assert_ne!(key("a}b"), key(&key("a}b")));
        assert!(escape("a\0b").is_err());
    }

    #[test]
    fn language_overrides_do_not_leak_across_paragraph_groups() {
        let out = export(concat!(
            "language-start 1 \n\n|en\tYu-Mark\texample\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|YuMark & example \\input{example}\n",
            "language-end 1 \n\n|\nparagraph 1 \n\n|\ntext 1 \n\n|YuMark example\n",
        ))
        .unwrap();
        assert!(out.contains(r"Yu\-Mark \& \mbox{example} \textbackslash{}input\{example\}"));
        assert!(out.contains("\n\nYuMark example\n"));
        assert!(
            export("language-start 1 \n\n|en\tfoo}\\input{bar\nlanguage-end 1 \n\n|\n").is_err()
        );
    }

    #[test]
    fn unresolved_references_preserve_keys_without_binding_to_unrelated_numbers() {
        let tex = export(concat!(
            "text 1 tex-missing-eqref\neq:missing\n|(??)\n",
            "text 1 tex-missing-ref\ntexref1\n|??\n",
            "section 1 section\ntexref1\n|Later\n",
            "text 1 tex-missing-pageref\nother\n|??\n",
        ))
        .unwrap();
        assert!(
            tex.contains(r"\eqref{eq:missing}\ref{yu:pending:texref1}"),
            "{tex}"
        );
        assert!(tex.contains(r"\pageref{other}"));
        assert!(export("text 1 tex-missing-input\nname\n|??\n").is_err());
        let encoded = export("text 1 tex-missing-ref\nx}\\input{a\n|??\n").unwrap();
        assert!(!encoded.contains(r"\input{"));
    }

    #[test]
    fn display_ink_and_size_stay_local_to_one_equation() {
        let tex = export(concat!(
            "amsart 0 \n\n|10 letter 0 document left\n",
            "text 1 \n\n|Before\n",
            "article-size 0 \n\n|7\narticle-ink 0 \n\n|255 0 0\n",
            "display 1 \n\n|<mi>x</mi>\n",
            "text 1 \n\n|between\n",
            "article-ink 0 \n\n|0 0 255\ndisplay 1 \n\n|<mi>y</mi>\n",
            "text 1 \n\n|after\n",
        ))
        .unwrap();
        assert_eq!(tex.matches(r"\usepackage{xcolor}").count(), 1, "{tex}");
        assert!(
            tex.contains("\\begingroup\\scriptsize\n\\color[RGB]{255,0,0}\n\\begin{equation*}"),
            "{tex}"
        );
        // Restore the untagged equation's ink inside math so amsthm
        // can still inspect the display skip in vertical mode.
        assert!(
            tex.contains(
                "\\begin{equation*}\n  \\textcolor[RGB]{0,0,255}{y}\n\\end{equation*}\nafter"
            ),
            "{tex}"
        );
        assert_eq!(
            tex.matches("\\end{equation*}\n\\endgroup").count(),
            1,
            "{tex}"
        );
    }

    #[test]
    fn displays_in_items_keep_structure_without_empty_paragraphs() {
        let tex = export(concat!(
            "amsart 0 \n\n|11 letter 0 document left\n",
            "statement-end 1 list\ndecimal 4 0 -1 false\n|\n",
            "list-start 1 sequence\ndecimal\n|0 4\ntext 1 \n\n|For\n",
            "display 1 \n\n|<mi>x</mi>\nparagraph 1 \n\n|\ntext 1 \n\n|then.\n",
            "list-item 1 sequence\ndecimal\n|0 5\ntext 1 \n\n|For\n",
            "display 1 \n\n|<mi>y</mi>\nparagraph 1 \n\n|\ntext 1 \n\n|also.\n",
            "statement-end 1 list\nend\n|\n",
        ))
        .unwrap();
        assert_eq!(
            tex.matches("  \\item For\n  \\begin{equation*}").count(),
            2,
            "{tex}"
        );
        assert!(tex.contains("  then.\n  \\item For"), "{tex}");
        assert!(tex.contains("  also.\n\\end{enumerate}"), "{tex}");
    }

    #[test]
    fn outline_links_text_and_page_numbers() {
        let out = export("outline 1 \n\n|\n").unwrap();
        assert!(out.contains("\\hypersetup{linktoc=all}\n"));
        assert!(out.contains("\\tableofcontents\n"));
        assert!(!export("text 1 \n\n|plain\n").unwrap().contains("linktoc="));
    }

    #[test]
    fn nested_lists_follow_item_depth_and_marker_kind() {
        let out = export(concat!(
            "list-start 1 \n\n|0 9\ntext 1 \n\n|Outer\n",
            "list-item 1 \n\n|1 -\ntext 1 \n\n|Inner\n",
            "list-item 1 \n\n|2 -\ntext 1 \n\n|Child\n",
            "list-item 1 \n\n|1 -\ntext 1 \n\n|Next\n",
            "list-item 1 \n\n|1 3\ntext 1 \n\n|Third\n",
            "list-item 1 \n\n|0 10\ntext 1 \n\n|Last\n",
        ))
        .unwrap();
        assert_eq!(out.matches("\\begin{itemize}").count(), 2);
        assert_eq!(out.matches("\\begin{enumerate}").count(), 2);
        assert!(out.contains("\\setcounter{enumi}{8}"));
        assert!(out.contains("\\setcounter{enumii}{2}"));
        assert!(out.contains("\\end{itemize}\n    \\item Next"));
        assert!(out.contains("\\end{enumerate}\n  \\item Last"));
        assert!(export("list-item 1 \n\n|0 -\n").is_err());
        assert!(export("list-start 1 \n\n|0 -\nlist-item 1 \n\n|2 -\n").is_err());
    }

    #[test]
    fn proof_titles_keep_their_shape_and_protect_both_optional_arguments() {
        let tex = export(concat!(
            "proof-start 1 auto\nupright normal Proof\n|[Case & proof]\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|First.\nproof-end 1 \n\n|\n",
            "proof-start 1 auto\nnormal Proof\n|An [ordinary] case\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Next.\nproof-end 1 \n\n|\n",
            "proof-start 1 auto\nupright normal Proof\n|Proof\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Last.\nproof-end 1 \n\n|\n",
            "proof-start 1 auto\nnormal Proof\n|Proof\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Done.\nproof-end 1 \n\n|\n",
        ))
        .unwrap();
        for expected in [
            "\\begin{proof}[\\textup{[Case \\& proof]}]\n  First.",
            "\\begin{proof}[{{An [ordinary] case}}]\n  Next.",
            "\\begin{proof}[\\textup{Proof}]\n  Last.",
            "\\begin{proof}\n  Done.",
        ] {
            assert!(tex.contains(expected), "{expected} missing in {tex}");
        }
    }

    #[test]
    fn a_citation_at_the_start_of_a_proof_is_not_a_title() {
        let tex = export("proof-start 1 \n\n|Proof\nparagraph 1 \n\n|\ntext 1 \n\n|[Ref] First.\nproof-end 1 \n\n|\n").unwrap();
        assert!(
            tex.contains("\\begin{proof}{}\n  [Ref] First.\n\\end{proof}"),
            "{tex}"
        );
    }

    #[test]
    fn explicit_word_space_has_its_own_latex_command() {
        let out = export(concat!(
            "paragraph 1 \n\n|\ntext 1 word-space\n\n|\u{a0}\n",
            "text 1 \n\n|Next sentence.\n",
        ))
        .unwrap();
        assert!(out.contains(r"{\space}Next sentence."), "{out}");
    }

    #[test]
    fn an_author_keeps_notes_as_thanks_without_expanding_them_into_the_name() {
        let input = concat!(
            "paragraph 1 title\n\n|front\ntext 1 \n\n|Title\n",
            "paragraph 1 author\n\n|front\ntext 1 \n\n|Name\nthanks-start 1 \n\n|\n",
            "text 1 \n\n|A&B\nthanks-end 1 \n\n|\n",
            "paragraph 1 author\n\n|front\ntext 1 \n\n|Other\n",
        );
        let out = export(input).unwrap();
        assert!(
            out.contains(r"\author{Name\thanks{A\&B} \and Other}"),
            "{out}"
        );
        assert!(export(&input.replace("thanks-end", "broken")).is_err());
        let with_break = input.replace("A&B", "A&B\nline-break 1 \n\n|\ntext 1 \n\n|Office");
        let out = export(&with_break).unwrap();
        assert!(
            out.contains("\\author{Name\\thanks{A\\&B\\\\\n    Office} \\and Other}"),
            "{out}"
        );
    }

    #[test]
    fn leading_brackets_are_list_content() {
        let out = export("list-start 1 \n\n|0 -\ntext 1 \n\n|[A] cited\n").unwrap();
        assert!(out.contains(r"\item {}[A] cited"));
    }

    #[test]
    fn plain_text_and_math_use_available_ams_commands() {
        assert_eq!(
            super::escape("1¼a 2½b 3¾c").unwrap(),
            r"1\textonequarter{}a 2\textonehalf{}b 3\textthreequarters{}c"
        );
        let out = super::escape("ℓ∈A ⇒ B ― ≉≢≄⇜").unwrap();
        for cmd in [
            r"\ell",
            r"\in",
            r"\Rightarrow",
            r"\textemdash{}",
            r"\not\approx",
            r"\not\equiv",
            r"\not\simeq",
            r"\reflectbox",
        ] {
            assert!(out.contains(cmd), "{cmd} missing in {out}");
        }
    }

    #[test]
    fn explicit_emphasis_retains_the_surrounding_group_and_nested_weight() {
        let spans = concat!(
            "paragraph 1 \n\n|\ninline-rule 0 rule\nemph\n|\n",
            "text 1 \n\n|one \ninline-rule 0 rule\nstrong\n|\ntext 1 \n\n|two\n",
            "inline-rule 0 rule\nend\n|\ntext 1 \n\n| three\ninline-rule 0 rule\nend\n|\n",
        );
        let out = export(spans).unwrap();
        assert!(out.contains(r"\emph{one \textbf{two} three}"), "{out}");
        assert!(!out.contains("{ulem}"));
        let reset = spans
            .replace("emph\n|", "normal\n|")
            .replace("strong\n|", "sans\n|");
        assert!(
            export(&reset)
                .unwrap()
                .contains(r"\textnormal{one \textsf{two} three}")
        );
        let broken = spans.replacen("end\n|", "italic\n|", 1);
        assert!(export(&broken).is_err());
    }

    #[test]
    fn upright_text_retains_the_enclosing_family() {
        let spans = concat!(
            "paragraph 1 \n\n|\ninline-rule 0 rule\nsans\n|\n",
            "inline-rule 0 rule\nupright\n|\ntext 1 \n\n|(UI)\n",
            "inline-rule 0 rule\nend\n|\ninline-rule 0 rule\nend\n|\n",
        );
        let out = export(spans).unwrap();
        assert!(out.contains(r"\textsf{\textup{(UI)}}"), "{out}");
    }

    #[test]
    fn selected_and_wildcard_works_share_sort_order_with_pdf() {
        let source = concat!(
            "citation 1 \n\n|z\nstatement-end 1 layout\nnocite a\n|\n",
            "catalogue 1 \n\n|\nwork 1 \nZulu\n|z\t[1]\tLast\n",
            "work 1 \nBeta\n|b\t[2]\tMiddle\nwork 1 \nÅngström\n|a\t[3]\tFirst\n"
        );
        let selected = export(source).unwrap();
        assert!(selected.contains(r"\cite{z}"));
        assert!(!selected.contains("Middle"));
        assert!(selected.find("First").unwrap() < selected.find("Last").unwrap());
        let all = export(&source.replace("nocite a", "nocite a,*")).unwrap();
        assert_eq!(all.matches(r"\bibitem").count(), 3);
        assert!(all.find("First").unwrap() < all.find("Middle").unwrap());
        assert!(all.find("Middle").unwrap() < all.find("Last").unwrap());
    }

    #[test]
    fn text_symbols_keep_their_own_spelling_in_the_outline() {
        let tex = export(concat!(
            "section 1 section\none\n|Part △\n",
            "paragraph 1 \n\n|\ndivision 1 section\ntwo\n|\ntext 1 \n\n|Next △\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Another △\n"
        ))
        .unwrap();
        assert_eq!(
            tex.matches(r"\texorpdfstring{\ensuremath{\triangle}}{△}")
                .count(),
            2
        );
        assert!(tex.contains(r"Another \ensuremath{\triangle}"));
    }

    #[test]
    fn run_in_titles_keep_class_numbering_and_inline_content() {
        let source = concat!(
            "paragraph 1 \n\n|\nrunin-start 1 layout\nparagraph\n|Short ] title\n",
            "text 1 \n\n|An \n",
            "inline 1 \n\n|<mi>x</mi>\n",
            "runin-end 1 \n\n|\ntext 1 \n\n|Body.\n",
            "paragraph 1 \n\n|\nrunin-start 1 layout\nsubparagraph*\n|\n",
            "text 1 \n\n|Step\nrunin-end 1 \n\n|\ntext 1 \n\n|Continue.\n"
        );
        let tex = export(source).unwrap();
        assert!(
            tex.contains(r"\paragraph[{Short ] title}]{An \texorpdfstring{$ x $}{x}}"),
            "{tex}"
        );
        assert!(tex.contains(r"\subparagraph*{Step}"));
        assert!(!tex.contains("secnumdepth"));
        assert!(!tex.contains("yuStatements"));
        assert!(export(&source.replace("paragraph\n|Short", "paragraph*\n|Short")).is_err());
        assert!(export(&source.replace("runin-end", "paragraph")).is_err());
        let deep = export("paragraph 1 \n\n|\ndivision 4 section\na\n|Deeper\n").unwrap();
        assert!(deep.contains(r"\setcounter{secnumdepth}{4}"), "{deep}");
    }

    #[test]
    fn formula_in_a_heading_has_a_readable_pdf_bookmark_only_there() {
        let tex = export(concat!(
            "paragraph 1 \n\n|\ndivision 1 section\ns\n|\ntext 1 \n\n|Endpoint ",
            "\ninline 1 \n\n|<mi>q</mi><mo>=</mo><mn>0</mn>\n",
            "paragraph 1 \n\n|\ninline 1 \n\n|<mi>q</mi><mo>=</mo><mn>0</mn>\n"
        ))
        .unwrap();
        assert!(
            tex.contains(r"\section{Endpoint \texorpdfstring{$ q = 0 $}{q=0}}\label{s}"),
            "{tex}"
        );
        assert_eq!(tex.matches(r"\texorpdfstring").count(), 1);
        assert_eq!(tex.matches("$ q = 0 $").count(), 2);
    }

    #[test]
    fn citations_follow_first_use_without_needing_bibtex() {
        let out = export(concat!(
            "citation 1 \n\n|y\ncitation 1 \n\n|x\ncitation 1 \n\n|y\n",
            "catalogue 1 \n\n|\nwork 1 \n\n|x\t[1]\tOne\nwork 1 \n\n|y\t[2]\tTwo\n"
        ))
        .unwrap();
        assert_eq!(out.matches("\\bibitem").count(), 2);
        assert!(out.find("\\bibitem{y}").unwrap() < out.find("\\bibitem{x}").unwrap());
        let located = export(concat!(
            "citation 1 \n\n|x\tThm. 2\ncitation 1 \n\n|x\t[A] & B\n",
            "catalogue 1 \n\n|\nwork 1 \n\n|x\t[1]\tOne\n"
        ))
        .unwrap();
        assert!(
            located.contains(r"\cite[Thm. 2]{x}\cite[{{[A] \& B}}]{x}"),
            "{located}"
        );
        assert_eq!(located.matches(r"\bibitem{x}").count(), 1);
        let mixed = export(concat!(
            "citation 1 citation-note\n\n|x\ntext 1 \n\n|Sec. [a] & 3\n",
            "text 1 citation-end\n\n|]\ntext 1 \n\n|.\n",
            "catalogue 1 \n\n|\nwork 1 \n\n|x\t[1]\tOne\n"
        ))
        .unwrap();
        assert!(mixed.contains(r"\cite[{{Sec. [a] \& 3}}]{x}."), "{mixed}");
        assert!(export("citation 1 citation-note\n\n|x\n").is_err());
        assert!(export("citation 1 \n\n|x\ncatalogue 1 \n\n|\n").is_err());
    }

    #[test]
    fn uncited_work_is_not_required_to_have_a_latex_spelling() {
        let works = concat!(
            "catalogue 1 \n\n|\nwork 1 formatted\n\n|x\t[1]\tx\n",
            "inline 1 \n\n|<unknown></unknown>\nend-work 1 \n\n|\n",
            "work 1 \n\n|y\t[2]\tPaper\n"
        );
        let visible = export(&format!("citation 1 \n\n|y\n{works}")).unwrap();
        assert!(visible.contains(r"\bibitem{y} Paper"));
        assert!(!visible.contains("unknown"));
        assert!(export(&format!("citation 1 \n\n|x\n{works}")).is_err());
    }

    #[test]
    fn ams_drawing_uses_the_same_physical_em_as_the_article() {
        let input = concat!(
            "amsart 0 \n\n|11 letter 0 document left\n",
            "drawing 1 \n\n|12000 9000\tTt -90 750 4500 950 0 0 0 center Height\n"
        );
        let out = export(input).unwrap();
        assert!(out.contains(r"\documentclass[11pt]{amsart}"));
        assert!(out.contains(r"\fontsize{11.00000bp}"));
        assert!(out.contains(r"\node[anchor=center,rotate=90,"));
    }

    #[test]
    fn migrated_articles_export_the_printable_area_not_source_guides() {
        let input = concat!(
            "paper 1 layout\njs-v1 class=article unit=10 em=10.9 zw=10 left=40 top=50 ",
            "width=430 height=620 leading=17 indent=10 parskip=5.2 top_skip=10.9 footskip=30 ipaex=true columns=2 gutter=12 columnrule=0.4 guides=omitted\n|550 800\n",
            "paragraph 1 layout\ntitle\n|front\ntext 1 \n\n|試験\n",
            "paragraph 1 layout\nsection-star\n|\nsection 1 section\n\n|章\n",
            "statement-end 1 layout\nproof 5978\n|\ntext 1 tex-italic\n\n|Step 1.\n",
            "statement-end 1 layout\nline qed 399\n|\nstatement-end 1 layout\nafter-proof 5978\n|\n"
        );
        let out = export(input).unwrap();
        for token in [
            r"\documentclass[a4paper,11pt,twocolumn]{article}",
            "textwidth=430.000000bp",
            r"\setlength{\columnsep}{12.000000bp}",
            r"\setlength{\parskip}{5.200000bp}",
            r"\setlength{\topskip}{10.900000bp}",
            r"\setlength{\footskip}{30.000000bp}",
            r"\IfFontExistsTF{IPAexMincho}",
            r"\title{試験}",
            r"\section*{章}",
            r"\textit{Step 1.}",
            r"\ensuremath{\square}",
        ] {
            assert!(out.contains(token), "{token}");
        }
        assert!(!out.contains("omitted"));
        for value in ["inf", "NaN", "-1", "99999", r"42}\input{x}"] {
            let invalid = export(&input.replace("width=430", &format!("width={value}"))).unwrap();
            assert!(!invalid.contains("{geometry}") && !invalid.contains(r"\input{"));
        }
    }

    #[test]
    fn imported_captions_have_their_own_counter_and_are_not_theorems() {
        let src = concat!(
            "paragraph 1 layout\ncaption\n|\nheading 1 texdoc-figure\nfig\n|図\n",
            "glue 1 \n\n|900 0 0\ntext 1 \n\n|図形 A&B\n",
            "paragraph 1 \n\n|\ntext 1 tex-strong\n\n|■\nauto-ref 1 tex-number\n\n|fig\n",
        );
        let tex = export(src).unwrap();
        assert!(tex.contains(r"\captionof{figure}{図形 A\&B}\label{fig}"));
        assert!(tex.contains(r"\counterwithout{figure}{section}"));
        assert!(tex.contains(r"\ensuremath{\blacksquare}") && tex.contains(r"\ref{fig}"));
        assert!(export(&src.replace("texdoc-figure", "other")).is_err());
        let table = export(&src.replace("texdoc-figure", "texchap-table")).unwrap();
        assert!(table.contains(r"\captionof{table}"));
        assert!(!table.contains(r"\counterwithout{table}{section}"));
    }

    #[test]
    fn flush_groups_keep_independent_lines_and_bibliography_boundaries() {
        let doc = export(concat!(
            "paragraph 1 layout\nflushright\n|\ntext 1 \n\n|First\n",
            "line-break 1 \n\n|\ntext 1 \n\n|[Second]\n",
            "paragraph 1 layout\nflushright next\n|\ntext 1 \n\n|Third\n",
            "paragraph 1 layout\nflushleft\n|\ntext 1 \n\n|Left\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Writer. \n",
            "glue 1 \n\n|newblock\ntext 1 \n\n|Title.\n",
        ))
        .unwrap();
        assert_eq!(doc.matches(r"\begin{flushright}").count(), 1);
        assert!(doc.contains("First\\\\\n  {}[Second]\n\n  Third"), "{doc}");
        assert!(
            doc.contains("\\begin{flushleft}\n  Left\n\\end{flushleft}"),
            "{doc}"
        );
        assert!(doc.contains(r"Writer. \newblock Title."), "{doc}");
    }

    #[test]
    fn manual_bibliography_and_migrated_refs_preserve_explicit_punctuation() {
        let input = concat!(
            "division 1 section\nstart\n|方法\n",
            "text 1 \n\n|第\nauto-ref 1 tex-number\n\n|start\ntext 1 \n\n|節 [\n",
            "ref 1 tex-bib\nbook\n|\ntext 1 \n\n|]\n",
            "caption 1 tex-bib\nbook\n|A&B\ntext 1 \n\n|x\u{2009}y\n"
        );
        let out = export(input).unwrap();
        assert!(out.contains(r"第\ref{start}節 [\hyperref[book]{A\&B}]"));
        assert!(out.contains(r"\phantomsection\label{book}A\&Bx\,y"));
        assert!(export(&input.replace("tex-bib\nbook\n|\n", "tex-bib\nmissing\n|\n")).is_err());
        assert!(export("statement-end 1 layout\nafter-statement\n|\n").is_err());
    }

    #[test]
    fn labels_resolve_forward_and_validate_family() {
        let intro = "auto-ref 1 \n\n|a\n";
        let s = "division 1 section\na\n|方法\n";
        let out = export(&format!("{intro}{s}")).unwrap();
        assert!(out.contains("第\\ref{a}節"));
        assert!(out.contains("program = xelatex"));
        assert!(export(intro).is_err());
        assert!(export(&s.repeat(2)).is_err());
        assert!(export(&format!("ref 1 equation\na\n|\n{s}")).is_err());
        assert!(export("defer 1 \n0\n|8\n").is_err());
    }
}
