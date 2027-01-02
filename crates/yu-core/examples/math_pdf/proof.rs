//! One in-memory typesetting session for the native editor and Wasm.
mod navigation;
#[cfg(any(target_arch = "wasm32", test))]
mod reveal;

use super::{bibliography, canvas, measure, now, origins, print, scene, texts};
#[cfg(not(target_arch = "wasm32"))]
use crate::effect::nominal::syntax::script::FrozenBoxes;
use serde::Serialize;
use std::{
    collections::{BTreeSet, HashMap},
    path::{Path, PathBuf},
    rc::Rc,
    sync::Arc,
};
#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::*;
use yu_core::effect::nominal::syntax::SourceFile;
use yu_core::effect::nominal::syntax::{
    Cause,
    script::{ManuscriptSession, RunError},
};
use yu_core::typeset::deferred::Evaluate;
use yu_core::typeset::pdf::{
    Settings,
    mixed::{self, BookTrace, LineCache, book::Book},
};

// Keep the optional, numeric page guide out of the manuscript grammar.
// Discard unrelated or malformed input without losing an editable preview.
fn attach_reference(commands: &mut String, guide: &str) {
    let Some((digest, rows)) = guide.strip_prefix("g1.").and_then(|s| s.split_once('|')) else {
        return;
    };
    if guide.len() > 768 * 1024
        || digest.len() != 32
        || !digest.bytes().all(|b| b.is_ascii_hexdigit())
        || rows.is_empty()
        || !rows
            .bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'.' | b',' | b'|' | b'~'))
    {
        return;
    }
    let kind = if commands.starts_with("beamer-169\n") {
        Some("layout slide-guide ")
    } else if texts::english_article(commands) {
        Some("layout article-guide ")
    } else {
        None
    };
    if let Some(prefix) = kind {
        if !commands.lines().any(|line| line.starts_with(prefix)) {
            if !commands.ends_with('\n') {
                commands.push('\n');
            }
            commands.push_str(prefix);
            commands.push_str(guide);
            commands.push('\n');
        }
    } else if let Some((at, length)) =
        commands.match_indices("layout js-v1 ").find_map(|(at, _)| {
            (at == 0 || commands[..at].ends_with('\n'))
                .then(|| (at, commands[at..].lines().next().unwrap().len()))
        })
    {
        if !commands[at..at + length].contains(" guides=") {
            commands.insert_str(at + length, &format!(" guides={guide}"));
        }
    }
}

#[test]
fn reference_input_is_data_and_cannot_add_layout_commands() {
    let mut commands = "layout js-v1 class=article\nparagraph\n".to_owned();
    let guide = "g1.11111111111111111111111111111111|1,2~3";
    attach_reference(&mut commands, &format!("{guide}\ntext injected"));
    assert!(!commands.contains("guides="));
    attach_reference(&mut commands, guide);
    assert!(commands.contains(&format!(" guides={guide}\nparagraph")));
    let mut slides = "beamer-169\nslide-start\nslide-end\n".to_owned();
    attach_reference(&mut slides, guide);
    assert!(slides.ends_with(&format!("layout slide-guide {guide}\n")));
    let mut article = "english-article\nlanguage-start en\nlanguage-end\n".to_owned();
    attach_reference(&mut article, &format!("{guide}\ntext injected"));
    assert!(!article.contains("guide"));
    attach_reference(&mut article, guide);
    attach_reference(&mut article, guide);
    assert_eq!(article.matches("layout article-guide ").count(), 1);
    assert!(article.ends_with(&format!("layout article-guide {guide}\n")));
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
pub struct Preview {
    entry: String,
    pub(super) compiler: ManuscriptSession,
    pub(super) citations: bibliography::index::Index,
    pub(super) lines: LineCache,
    fonts: print::Faces,
    tables: Rc<[measure::Table; 1]>,
    // Only the header changes when an edit needs new samples or runs.
    arguments: Vec<String>,
    metrics: Rc<[i32]>,
    math_samples: String,
    editing: bool,
    #[cfg(not(target_arch = "wasm32"))]
    saved: Option<Saved>,
}

// The current spelling or movable slide only. Preview edits borrow the
// accepted display commands and cannot update their own baseline.
#[cfg(not(target_arch = "wasm32"))]
struct Saved {
    commands: String,
    source: Arc<str>,
    files: Vec<SourceFile>,
    boxes: FrozenBoxes,
    texts: Rc<texts::Texts>,
}

#[derive(Debug, Serialize)]
#[serde(untagged)]
pub enum Problem {
    Located(String, PathBuf, usize, usize, usize),
    Message(String),
}

impl From<String> for Problem {
    fn from(message: String) -> Self {
        Self::Message(message)
    }
}

pub(super) fn diagnostic(
    message: &str,
    path: &Path,
    file: &str,
    range: std::ops::Range<usize>,
) -> Problem {
    let line = file[..range.start].bytes().filter(|&b| b == b'\n').count() + 1;
    Problem::Located(message.into(), path.into(), range.start, range.end, line)
}

#[derive(Serialize)]
pub struct Frame {
    pub width: f32,
    pub height: f32,
    pub count: usize,
    /// Logical slides index the half-open ranges of rendered steps.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub slides: Vec<SlideInfo>,
    pub reused: bool,
    pub paragraphs: usize,
    pub columns: usize,
    pub compile: f64,
    pub execute: f64,
    pub layout: f64,
    pub area: TextArea,
}

#[derive(Serialize)]
pub struct SlideInfo {
    pub title: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub insertions: Vec<usize>,
    pub first: usize,
    pub end: usize,
}

fn slide_index(
    paragraphs: &[mixed::Paragraph],
    pages: Vec<std::ops::Range<usize>>,
) -> Vec<SlideInfo> {
    let mut slides: Vec<_> = pages
        .into_iter()
        .map(|range| SlideInfo {
            title: String::new(),
            insertions: Vec::new(),
            first: range.start,
            end: range.end,
        })
        .collect();
    if !slides.is_empty() {
        for p in paragraphs {
            if let Some(s) = p.slide.as_deref().filter(|s| s.title) {
                let title = &mut slides[s.page].title;
                // Preserve the rendered order of runs, never surface the
                // object replacement character as a broken glyph in the UI.
                for word in p.plain_text().split_whitespace() {
                    if !title.is_empty() {
                        title.push(' ')
                    }
                    title.extend(word.chars().map(|c| if c == '\u{fffc}' { '…' } else { c }));
                }
            }
        }
    }
    slides
}

pub type TextArea = yumark_editor::Area<PlacedArea>;

/// The renderer also knows which object is repeated across slide steps.
/// Only the shared page geometry and editable ranges cross the wire.
#[derive(Serialize)]
pub struct PlacedArea {
    #[cfg(not(target_arch = "wasm32"))]
    #[serde(skip)]
    pub(crate) id: usize,
    #[serde(flatten)]
    panel: yumark_editor::Panel,
}

impl std::ops::Deref for PlacedArea {
    type Target = yumark_editor::Panel;
    fn deref(&self) -> &Self::Target {
        &self.panel
    }
}

fn fixed_areas(
    paragraphs: &[mixed::Paragraph],
    sources: Vec<Option<origins::PanelSource>>,
    slides: &[SlideInfo],
) -> Vec<PlacedArea> {
    let mut result = vec![];
    let mut at = 0;
    for run in paragraphs.chunk_by(|a, b| a.slide == b.slide) {
        let first = at;
        at += run.len();
        if let Some(slide) = run[0].slide.as_deref()
            && let Some(panel) = slide.panel
        {
            let range = &slides[slide.page];
            for page in range.first + slide.step..range.end {
                result.push(PlacedArea {
                    #[cfg(not(target_arch = "wasm32"))]
                    id: panel.id,
                    panel: yumark_editor::Panel {
                        page,
                        first,
                        end: at,
                        x: panel.x,
                        y: panel.y,
                        width: panel.width,
                        height: panel.height,
                        wrap: panel.wrap,
                        source: sources.get(panel.id).cloned().flatten(),
                    },
                });
            }
        }
    }
    result
}

/// Immutable result of a whole book layout. Only a requested page range
/// crosses into JS. A failed or superseded edit can leave the old book open.
#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
pub struct Proof {
    pub(crate) entry: String,
    pub(crate) frame: Frame,
    pub(crate) pages: Vec<Vec<canvas::Item>>,
    pub(crate) entries: Vec<origins::Entry>,
    pub(crate) starts: Vec<usize>,
    pub(crate) edition: print::Edition,
    navigation: navigation::Navigation,
    #[cfg(any(target_arch = "wasm32", test))]
    captured: Option<reveal::Captured>,
}

// One splice per visible page and a separate one for the source map.
// Reflow can change both lengths. Never count a shared element twice.
#[derive(Serialize)]
struct Splice<'a, T> {
    start: usize,
    end: usize,
    items: &'a [T],
}

fn changes<'a, T>(old: &[T], new: &'a [T], same: impl Fn(&T, &T) -> bool) -> Splice<'a, T> {
    let start = old.iter().zip(new).take_while(|(a, b)| same(a, b)).count();
    let suffix = old[start..]
        .iter()
        .rev()
        .zip(new[start..].iter().rev())
        .take_while(|(a, b)| same(a, b))
        .count();
    Splice {
        start,
        end: old.len() - suffix,
        items: &new[start..new.len() - suffix],
    }
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
impl Proof {
    /// Export this immutable revision, including offscreen pages.
    pub fn pdf(&self) -> Result<Vec<u8>, String> {
        #[cfg(target_arch = "wasm32")]
        if self.captured.is_none() {
            return Err("transient spelling has no PDF".into());
        }
        self.edition.pdf()
    }

    #[cfg(target_arch = "wasm32")]
    pub fn info(&self) -> Result<String, String> {
        serde_json::to_string(&self.frame).map_err(|e| e.to_string())
    }

    /// Navigation data for the immutable edition, also exposed to Wasm readers.
    #[cfg(target_arch = "wasm32")]
    pub fn navigation_json(&self, first: usize, end: usize) -> Result<String, String> {
        if first > end || end > self.pages.len() {
            return Err("invalid page range".into());
        }
        Ok(self.navigation.view(first, end).to_string())
    }

    pub fn view(&self, first: usize, end: usize) -> Result<String, String> {
        #[derive(Serialize)]
        struct View<'a> {
            first: usize,
            pages: &'a [Vec<canvas::Item>],
            map: origins::Map<'a, &'a [origins::Entry]>,
        }
        let pages = self.pages.get(first..end).ok_or("invalid page range")?;
        let entries = &self.entries[self.starts[first]..self.starts[end]];
        serde_json::to_string(&View {
            first,
            pages,
            map: origins::Map {
                file: &self.entry,
                entries,
            },
        })
        .map_err(|e| e.to_string())
    }

    pub fn patch(&self, previous: &Proof, first: usize, end: usize) -> Result<String, String> {
        #[derive(Serialize)]
        struct Patch<'a> {
            first: usize,
            pages: Vec<Splice<'a, canvas::Item>>,
            entries: Splice<'a, origins::Entry>,
        }
        let old = previous
            .pages
            .get(first..end)
            .ok_or("invalid previous page range")?;
        let new = self.pages.get(first..end).ok_or("invalid page range")?;
        let pages = old
            .iter()
            .zip(new)
            .map(|(a, b)| changes(a, b, PartialEq::eq))
            .collect();
        let entries = changes(
            &previous.entries[previous.starts[first]..previous.starts[end]],
            &self.entries[self.starts[first]..self.starts[end]],
            origins::Entry::same_location,
        );
        serde_json::to_string(&Patch {
            first,
            pages,
            entries,
        })
        .map_err(|e| e.to_string())
    }
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
impl Preview {
    /// Add the optional script alphabet before sharing the initial tables.
    pub fn add_script(&mut self, bytes: Vec<u8>) -> bool {
        let Some(tables) = Rc::get_mut(&mut self.tables) else {
            return false;
        };
        if !tables[0].install_script(bytes) {
            return false;
        }
        self.metrics = tables[0].values().collect();
        true
    }

    /// Install the complete optional family once, before building a proof
    /// or an editing session. An absent or invalid set keeps the base pair.
    pub fn add_roman(
        &mut self,
        regular: Vec<u8>,
        bold: Vec<u8>,
        footnote: Vec<u8>,
        caps: Vec<u8>,
        script: Vec<u8>,
    ) -> bool {
        let extra = [regular, bold, footnote, caps, script];
        if self.fonts.bodies.len() != 2 || !texts::roman_faces(&extra) {
            return false;
        }
        self.fonts.bodies.extend(extra.map(krilla::Data::from));
        self.lines = LineCache::default();
        true
    }

    // Only the native directory loader passes a nested font collection.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn add_japanese(&mut self, family: Vec<Vec<u8>>) {
        if self.fonts.bodies.len() == 7 && texts::extended_fonts(&family).is_some() {
            self.fonts
                .bodies
                .extend(family.into_iter().map(krilla::Data::from));
        }
    }

    /// Isolate the transient editing view from the compiled paper, its
    /// citations and line cache. Only immutable font data is shared.
    pub fn editing_session(&self) -> Preview {
        Self {
            entry: self.entry.clone(),
            compiler: ManuscriptSession::new(Path::new(&self.entry), "paper", "site"),
            citations: Default::default(),
            lines: LineCache::default(),
            fonts: self.fonts.clone(),
            tables: self.tables.clone(),
            arguments: self.arguments.clone(),
            metrics: self.metrics.clone(),
            math_samples: self.math_samples.clone(),
            editing: true,
            #[cfg(not(target_arch = "wasm32"))]
            saved: None,
        }
    }
}

impl Preview {
    pub fn open(
        entry: &str,
        compiler: ManuscriptSession,
        symbols: &str,
        math: Vec<u8>,
        regular: Vec<u8>,
        bold: Vec<u8>,
    ) -> Result<Self, String> {
        // An empty probe list requests the same repertoire as the native
        // renderer. Explicit probes still work for custom font tests.
        let symbols = if symbols.is_empty() {
            measure::SYMBOLS
        } else {
            symbols
        };
        let table = measure::table(&math, symbols, true)?;
        let arguments = vec!["--flow".into(), symbols.to_owned()];
        let metrics = table.values().collect();
        Ok(Self {
            entry: entry.into(),
            compiler,
            citations: Default::default(),
            lines: LineCache::default(),
            fonts: print::Faces {
                bodies: vec![regular.into(), bold.into()],
                math: math.into(),
            },
            tables: Rc::new([table]),
            arguments,
            metrics,
            math_samples: String::new(),
            editing: false,
            #[cfg(not(target_arch = "wasm32"))]
            saved: None,
        })
    }

    pub fn glyph(&self, key: u32) -> Result<String, String> {
        canvas::outline(&self.fonts, &self.tables[0], key)
    }

    pub fn compose(
        &mut self,
        files: &HashMap<PathBuf, Arc<str>>,
        english: bool,
    ) -> Result<Proof, Problem> {
        // Only retry when a page suffix inside a formula needs a
        // different measure. Keep the preceding revision's samples.
        for pass in 0..3 {
            let proof = self.compose_pass(files, english)?;
            let samples = &proof.edition.scene.math_samples;
            if self.math_samples == *samples || pass == 2 {
                return Ok(proof);
            }
            self.math_samples.clone_from(samples);
        }
        unreachable!()
    }

    fn compose_pass(
        &mut self,
        files: &HashMap<PathBuf, Arc<str>>,
        english: bool,
    ) -> Result<Proof, Problem> {
        self.citations = Default::default();
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.saved = None;
        }
        let start = now();
        let entry = Path::new(&self.entry);
        let source = files
            .get(entry)
            .ok_or_else(|| format!("missing {}", self.entry))?;
        let mut literals = BTreeSet::new();
        let (script, reused) = self
            .compiler
            .compile_with_sources(source.clone(), files, |s| {
                literals.insert(s.to_owned());
            })
            .map_err(|e| {
                let path = e.source.as_deref().unwrap_or(entry);
                let body_message = e.yumark_body_message(english);
                let Some(file) = files.get(path).filter(|s| s.get(e.range.clone()).is_some())
                else {
                    let message = body_message.unwrap_or_else(|| format!("{:?}", e.cause));
                    return Problem::Message(format!(
                        "{}:{}..{}  {message}",
                        path.display(),
                        e.range.start,
                        e.range.end
                    ));
                };
                let message = body_message.unwrap_or_else(|| match e.cause {
                    Cause::Unknown(name) if english => format!("Unknown name “{name}”"),
                    Cause::Duplicate(name) if english => format!("Duplicate name “{name}”"),
                    Cause::Ambiguous(name) if english => format!("Ambiguous name “{name}”"),
                    Cause::Unknown(name) => format!("「{name}」という名前が見つかりません"),
                    Cause::Duplicate(name) => format!("「{name}」が重複しています"),
                    Cause::Ambiguous(name) => format!("「{name}」の候補が複数あります"),
                    cause => format!("{cause:?}"),
                });
                diagnostic(&message, path, file, e.range)
            })?;
        let compiled = now();
        // A document with only equation tags can have no other string
        // literals in math. Collect those runs before the empty fast path.
        texts::reference_texts(
            std::iter::once(source.as_ref())
                .chain(script.render_sources().iter().map(|s| s.text())),
            &mut literals,
        );
        let slides = texts::slide_math(source);
        let bodies = if slides
            || texts::japanese_article(source)
            || texts::sans_text(source)
            || texts::ams_text(source)
        {
            &self.fonts.bodies[..]
        } else {
            &self.fonts.bodies[..2]
        };
        let mut args = std::borrow::Cow::Borrowed(&self.arguments);
        if !self.math_samples.is_empty() {
            args.to_mut()
                .splice(1..1, ["--mpages".into(), self.math_samples.clone()]);
        }
        let texts = if literals.is_empty() && !slides && !texts::math_faces(source) {
            texts::Texts::default()
        } else {
            texts::Texts::prepare_flow(bodies, args.to_mut(), literals, source)
        };
        let mut out = Vec::new();
        let mut location = None;
        let (_, boxes) = script
            .run_preview_with_metrics(
                &mut out,
                65_536,
                &args,
                &self.metrics,
                |name| {
                    files
                        .get(&entry.with_file_name(name))
                        .cloned()
                        .ok_or_else(|| format!("missing manuscript resource {name:?}"))
                },
                |name, input, range| {
                    // A manuscript handler can answer a request for an existing
                    // attachment with its own text, even an identical string.
                    if let Some((path, file)) = files.get_key_value(&entry.with_file_name(name))
                        && Arc::ptr_eq(input, file)
                    {
                        location = Some((path, file, range));
                    }
                },
            )
            .map_err(|e| match (&e, location) {
                (RunError::Abort(message), Some((path, file, range))) => {
                    diagnostic(message, path, file, range)
                }
                _ => Problem::Message(format!("run: {e:?}")),
            })?;
        let ran = now();
        let mut commands = self
            .citations
            .resolve(
                String::from_utf8(out).map_err(|e| e.to_string())?,
                source,
                script.render_sources(),
            )
            .map_err(|error| {
                let Some((path, text, range)) =
                    error.location(entry, source, script.render_sources())
                else {
                    return Problem::Message(error.message);
                };
                let message = match error.missing {
                    Some(key) if english => format!("No bibliography entry for “{key}”"),
                    Some(key) => format!("参考文献に「{key}」が見つかりません"),
                    None => error.message,
                };
                diagnostic(&message, path, text, range)
            })?;
        // Hints are editor inputs for this revision, never author text.
        // The page builder also checks the digest of the measured rows.
        if let Some(guide) = files.get(Path::new(".yumark-reference")) {
            attach_reference(&mut commands, guide);
        }
        if let Some(data) = files.get(Path::new(".yumark-media")) {
            let sizes = scene::graphic::dimensions(data);
            scene::graphic::measure(&mut commands, |name| sizes.get(name).copied());
        }
        let mut layout = Layout {
            entry: &self.entry,
            fonts: &self.fonts,
            tables: &self.tables,
            lines: &mut self.lines,
        };
        let texts = Rc::new(texts);
        let proof = layout.typeset(Input {
            #[cfg(any(target_arch = "wasm32", test))]
            edit: None,
            commands: &commands,
            source,
            files: script.render_sources(),
            texts: texts.clone(),
            boxes: &boxes,
            reused,
            columns: script.reused_columns(),
            compile: compiled - start,
            execute: ran - compiled,
            #[cfg(not(target_arch = "wasm32"))]
            panels: if self.editing {
                PanelPass::Transient
            } else {
                PanelPass::Resolve(script)
            },
            ran,
        })?;
        #[cfg(not(target_arch = "wasm32"))]
        if self.editing
            || proof.frame.area.panels.iter().any(|p| {
                p.source
                    .as_ref()
                    .is_some_and(|s| s.x.is_some() && s.y.is_some())
            })
        {
            self.saved = Some(Saved {
                commands,
                source: source.clone(),
                files: script.render_sources().to_vec(),
                boxes: boxes.freeze(),
                texts,
            });
            return Ok(proof);
        }
        #[cfg(any(target_arch = "wasm32", test))]
        let proof = Proof {
            captured: (!self.editing).then(|| reveal::Captured {
                commands,
                source: source.clone(),
                files: script.render_sources().to_vec(),
            }),
            ..proof
        };
        Ok(proof)
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl Preview {
    /// Edit only an already expanded text span. The original command, its
    /// arguments and the rest of the manuscript are never executed here.
    pub(crate) fn draft(
        &mut self,
        target: &super::Reveal,
        original: &str,
        text: &str,
    ) -> Result<(Proof, usize), Problem> {
        let saved = self
            .saved
            .as_ref()
            .ok_or_else(|| Problem::Message("missing spelling layout".into()))?;
        let (commands, mapping) = target.rewrite(&saved.commands, original, text)?;
        let (mut proof, count) = self.replay(Some(&commands), PanelPass::Transient)?;
        mapping.restore(&mut proof)?;
        Ok((proof, count))
    }

    pub(crate) fn place(
        &mut self,
        panel: usize,
        x: u32,
        y: u32,
    ) -> Result<(Proof, usize), Problem> {
        self.replay(None, PanelPass::Moving { panel, x, y })
    }

    /// Both paper operations work from the last checked program. Only
    /// deferred layout callbacks may be entered while the pointer moves.
    fn replay(
        &mut self,
        spelling: Option<&str>,
        panels: PanelPass<'_>,
    ) -> Result<(Proof, usize), Problem> {
        use std::cell::Cell;
        struct Count<'a>(&'a dyn Evaluate, Cell<usize>);
        impl Evaluate for Count<'_> {
            fn evaluate(
                &self,
                id: usize,
                ask: &mut crate::typeset::deferred::Ask<'_>,
            ) -> Result<String, String> {
                self.1.set(self.1.get() + 1);
                self.0.evaluate(id, ask)
            }
        }
        let ran = now();
        let saved = self
            .saved
            .as_ref()
            .ok_or_else(|| Problem::Message("missing editor layout".into()))?;
        let evaluator = self
            .compiler
            .evaluate_frozen(&saved.boxes)
            .ok_or_else(|| Problem::Message("outdated editor layout".into()))?;
        let counted = Count(&evaluator, Cell::new(0));
        let proof = Layout {
            entry: &self.entry,
            fonts: &self.fonts,
            tables: &self.tables,
            lines: &mut self.lines,
        }
        .typeset(Input {
            #[cfg(any(target_arch = "wasm32", test))]
            edit: None,
            commands: spelling.unwrap_or(&saved.commands),
            panels,
            source: &saved.source,
            files: &saved.files,
            texts: saved.texts.clone(),
            boxes: &counted,
            reused: true,
            columns: 0,
            compile: 0.,
            execute: 0.,
            ran,
        })?;
        Ok((proof, counted.1.get()))
    }
}

struct Layout<'a> {
    entry: &'a str,
    fonts: &'a print::Faces,
    tables: &'a Rc<[measure::Table; 1]>,
    lines: &'a mut LineCache,
}

#[cfg(not(target_arch = "wasm32"))]
enum PanelPass<'a> {
    Resolve(&'a crate::effect::nominal::syntax::script::Script),
    Transient,
    Moving { panel: usize, x: u32, y: u32 },
}

struct Input<'a> {
    #[cfg(any(target_arch = "wasm32", test))]
    edit: Option<origins::Spelling<'a>>,
    #[cfg(not(target_arch = "wasm32"))]
    panels: PanelPass<'a>,
    source: &'a str,
    files: &'a [SourceFile],
    commands: &'a str,
    texts: Rc<texts::Texts>,
    boxes: &'a dyn Evaluate,
    reused: bool,
    columns: usize,
    compile: f64,
    execute: f64,
    ran: f64,
}

impl Layout<'_> {
    fn typeset(&mut self, input: Input<'_>) -> Result<Proof, Problem> {
        let Input {
            #[cfg(any(target_arch = "wasm32", test))]
            edit,
            #[cfg(not(target_arch = "wasm32"))]
            panels,
            commands,
            source,
            files,
            texts,
            boxes,
            reused,
            columns,
            compile,
            execute,
            ran,
        } = input;
        let fonts = self.fonts;
        let tables = self.tables;
        let entry = self.entry;
        let lines = &mut *self.lines;
        let bodies = if texts::extended(commands) {
            &fonts.bodies[..]
        } else if texts::english_article(commands)
            || texts::grid_roman(commands)
            || texts::extra_latin(commands)
        {
            &fonts.bodies[..fonts.bodies.len().min(7)]
        } else {
            &fonts.bodies[..2]
        };
        let mut sites = origins::Origins::new(true, files.to_vec());
        let (mut scene, paragraphs, labels) = scene::Scene::flow_observed(
            commands,
            &tables[..],
            1_000_000,
            Some((source, &mut sites)),
            &texts,
            bodies,
        )?;
        #[cfg(target_arch = "wasm32")]
        if let Some(image) = scene.images().next() {
            return Err(format!("slide image {:?} requires a native workspace", image.name).into());
        }
        #[cfg(any(target_arch = "wasm32", test))]
        let paragraphs = if let Some(edit) = edit {
            let mut display = paragraphs;
            sites
                .show_spelling(&mut display, edit)
                .ok_or_else(|| "no continuous source scope".to_owned())?;
            display
        } else {
            paragraphs
        };
        #[cfg(not(target_arch = "wasm32"))]
        let insertions = match &panels {
            PanelPass::Resolve(script) => sites.slide_insertions(source, script),
            _ => Vec::new(),
        };
        #[cfg(not(target_arch = "wasm32"))]
        let (paragraphs, sources) = match panels {
            PanelPass::Resolve(script) => (paragraphs, sites.panel_sources(source, script)),
            PanelPass::Transient => (paragraphs, Vec::new()),
            PanelPass::Moving { panel, x, y } => {
                // A placed block can contain several paragraphs. Move all
                // of them before the line breaker collects its exclusions.
                scene.move_image(panel, x, y);
                let mut moved = paragraphs;
                let mut found = false;
                for p in &mut moved {
                    if let Some(rect) = p.slide.as_mut().and_then(|s| s.panel.as_mut())
                        && rect.id == panel
                    {
                        rect.x = x;
                        rect.y = y;
                        found = true;
                    }
                }
                if !found {
                    return Err(Problem::Message("unknown slide panel".into()));
                }
                (moved, Vec::new())
            }
        };
        let mut book = scene.book.take().unwrap_or_else(|| {
            Book::symmetric(Settings {
                japanese: true,
                ..Settings::default()
            })
        });
        book.columns = scene.columns;
        let mut entries = Vec::new();
        let mut starts = Vec::new();
        let mut print = print::Pages::default();
        let mut geometry = navigation::Geometry::default();
        let pages = mixed::layout_book_deferred(
            &paragraphs,
            bodies,
            &book,
            book.line_clearance(),
            1_000_000,
            canvas::Sheets::new(&scene, &tables[0], &texts, &mut print),
            BookTrace {
                phase: &mut |_| {},
                placements: Some(&mut |p| {
                    // layout_book visits pages in order. Pages without
                    // placements share their successor's start.
                    if starts.len() <= p.page {
                        starts.resize(p.page + 1, entries.len());
                    }
                    geometry.place(&p, &paragraphs[p.paragraph]);
                    let anchor = paragraphs[p.paragraph].bottom_at;
                    sites.project(p, anchor, &mut entries)
                }),
            },
            Some(lines),
            Some(labels.deferred(boxes)),
        )
        .map_err(|e| match e {
            yu_core::typeset::pdf::Error::Deferred(msg) => msg,
            _ => format!("layout: {e:?}"),
        })?;
        starts.resize(pages.len() + 1, entries.len());
        #[allow(unused_mut)]
        let mut slides = slide_index(&paragraphs, std::mem::take(&mut print.slide_pages));
        #[cfg(not(target_arch = "wasm32"))]
        if slides.len() == insertions.len() {
            for (slide, points) in slides.iter_mut().zip(insertions) {
                if points.len() == slide.end - slide.first {
                    slide.insertions = points;
                }
            }
        }
        let (left, width, bottom) = book.preview_area();
        // The editor indexes this pair by physical page, including overlays.
        let left = if slides.is_empty() {
            left
        } else {
            [book.settings.margin_x; 2]
        };
        #[cfg(target_arch = "wasm32")]
        let sources = Vec::new();
        let frame = Frame {
            width: book.settings.width,
            height: book.settings.height,
            count: pages.len(),
            reused,
            paragraphs: if paragraphs.first().is_some_and(|p| p.slide.is_some()) {
                0
            } else {
                lines.reused_paragraphs()
            },
            columns,
            compile,
            execute,
            layout: now() - ran,
            area: TextArea {
                left,
                width,
                bottom,
                leading: book.settings.leading,
                em: book.settings.size,
                columns_at: book.columns.map(|c| c.start),
                gutter: book.columns.map_or(0., |c| c.gutter),
                panels: fixed_areas(&paragraphs, sources, &slides),
                wide: paragraphs
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| p.full_width.then_some(i))
                    .collect(),
            },
            slides,
        };
        scene.math_samples = labels.math_samples();
        Ok(Proof {
            #[cfg(any(target_arch = "wasm32", test))]
            captured: None,
            entry: entry.to_owned(),
            navigation: navigation::Navigation::build(
                source,
                &paragraphs,
                geometry,
                &labels,
                std::mem::take(&mut print.references),
                frame.width,
                frame.height,
            ),
            frame,
            edition: print::Edition {
                pages: print,
                scene,
                texts,
                fonts: fonts.clone(),
                tables: tables.clone(),
            },
            pages,
            entries,
            starts,
        })
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl Proof {
    // A different spelling can use the same outline. Compare the text
    // separately and keep the browser selection intact on unchanged pages.
    pub fn selection(
        &self,
        previous: Option<&Proof>,
        first: usize,
        end: usize,
    ) -> Vec<Option<Vec<print::selection::Run>>> {
        (first..end)
            .map(|page| {
                let runs = self.edition.selection(page);
                (!previous.is_some_and(|p| p.edition.selection(page) == runs)).then_some(runs)
            })
            .collect()
    }

    pub fn navigation(&self, first: usize, end: usize) -> serde_json::Value {
        self.navigation.view(first, end)
    }

    pub fn links(&self, first: usize, end: usize) -> Vec<serde_json::Value> {
        self.edition.pages.links(first, end)
    }

    pub fn count(&self) -> usize {
        self.pages.len()
    }

    pub fn glyphs(&self, first: usize, end: usize) -> impl Iterator<Item = u32> + '_ {
        self.pages[first..end]
            .iter()
            .flatten()
            .filter_map(|item| match item {
                canvas::Item::Glyph(key, ..) => Some(*key),
                _ => None,
            })
    }

    pub fn locate(&self, path: &Path, offset: usize) -> Option<&origins::Entry> {
        self.entries
            .iter()
            .filter_map(|item| {
                item.distance(Path::new(&self.entry), path, offset)
                    .map(|score| (score, item))
            })
            .min_by_key(|(score, _)| *score)
            .map(|(_, e)| e)
    }
}
