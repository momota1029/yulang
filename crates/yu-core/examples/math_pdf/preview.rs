//! In-memory Wasm entry for the local preview. The worker owns the fonts,
//! one successful image and a single generation of paragraph measurements.
#![cfg(target_arch = "wasm32")]
mod bibliography;
mod canvas;
mod measure;
mod origins;
mod painter;
mod panels;
#[cfg(feature = "preview-cache")]
mod preview_cache;
mod print;
#[allow(dead_code)] // standalone proof sheets
mod scene;
mod texts;

use krilla::Data;
use serde::Serialize;
use std::{
    collections::{BTreeSet, HashMap},
    path::{Path, PathBuf},
    rc::Rc,
    sync::Arc,
};
use wasm_bindgen::prelude::*;
use yu_core::effect::nominal::syntax::{
    Cause,
    script::{Host, ManuscriptSession, RunError},
};
use yu_core::typeset::pdf::{
    Settings,
    mixed::{self, BookTrace, LineCache, book::Book},
};

#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(js_namespace = performance, js_name = now)]
    fn now() -> f64;
}

#[wasm_bindgen]
pub struct Preview {
    compiler: ManuscriptSession,
    citations: bibliography::index::Index,
    lines: LineCache,
    fonts: [Data; 3],
    tables: Rc<[measure::Table; 1]>,
    arguments: Vec<String>,
}

// Both the compiler and the resource decoder return UTF-8 byte ranges.
// Only present a link into the very same revision that supplied the text.
fn diagnostic(message: &str, path: &Path, file: &str, range: std::ops::Range<usize>) -> JsValue {
    let line = file[..range.start].bytes().filter(|&b| b == b'\n').count() + 1;
    JsValue::from(vec![
        JsValue::from_str(message),
        JsValue::from_str(&path.to_string_lossy()),
        (range.start as u32).into(),
        (range.end as u32).into(),
        (line as u32).into(),
    ])
}

fn editor() -> ManuscriptSession {
    ManuscriptSession::new(Path::new("main.yu"), "paper", "site")
}

fn initial_editor() -> ManuscriptSession {
    #[cfg(feature = "preview-cache")]
    if let Some(session) = preview_cache::take() {
        return session;
    }
    editor()
}

#[derive(Serialize)]
struct Frame {
    width: f32,
    height: f32,
    count: usize,
    reused: bool,
    paragraphs: usize,
    columns: usize,
    compile: f64,
    execute: f64,
    layout: f64,
}

/// Immutable result of a whole book layout. Only a requested page range
/// crosses into JS. A failed or superseded edit can leave the old book open.
#[wasm_bindgen]
pub struct Proof {
    frame: Frame,
    pages: Vec<Vec<canvas::Item>>,
    entries: Vec<origins::Entry>,
    starts: Vec<usize>,
    edition: print::Edition,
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

#[wasm_bindgen]
impl Proof {
    /// Export this immutable revision, including offscreen pages.
    pub fn pdf(&self) -> Result<Vec<u8>, String> {
        self.edition.pdf()
    }

    pub fn info(&self) -> Result<String, String> {
        serde_json::to_string(&self.frame).map_err(|e| e.to_string())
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
                file: "main.yu",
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

#[wasm_bindgen]
impl Preview {
    /// F12 and Ctrl+Space use an isolated index of the open sources.
    /// No read from disk and no change to the compiled manuscript.
    pub fn inspect(
        &self,
        json: &str,
        active: &str,
        offset: usize,
        complete: bool,
    ) -> Result<String, String> {
        let sources: HashMap<PathBuf, Arc<str>> =
            serde_json::from_str(json).map_err(|e| e.to_string())?;
        let path = Path::new(active);
        let text = sources.get(path).ok_or("missing active file")?;
        let lib = yu_core::effect::nominal::syntax::Prelude::standard()
            .map_err(|e| format!("{:?}", e.cause))?;
        if complete
            && text
                .get(..offset)
                .is_some_and(|prefix| prefix.ends_with("::"))
        {
            let names = lib.editor_members(path, text, Some(&sources), offset);
            return serde_json::to_string(&names).map_err(|e| e.to_string());
        }
        let entry = Path::new("main.yu");
        if complete
            && text
                .get(..offset)
                .is_some_and(|prefix| prefix.ends_with('\\') || prefix.ends_with("]:"))
        {
            let names = lib.editor_commands(entry, path, text, Some(&sources), offset);
            return serde_json::to_string(&names).map_err(|e| e.to_string());
        }
        let index = lib.editor_names(entry, &sources);
        let current = index.files.iter().position(|file| file.path == path);
        if complete {
            let names: BTreeSet<_> = index
                .symbols
                .iter()
                .filter(|s| {
                    Some(s.file) == current && s.scope.start <= offset && offset <= s.scope.end
                })
                .map(|s| &s.name)
                .collect();
            return serde_json::to_string(&names).map_err(|e| e.to_string());
        }
        let target = current.and_then(|id| {
            let token = index.files[id].token_at(offset)?;
            let symbol = &index.symbols[token.symbol?];
            Some((&index.files[symbol.file].path, &symbol.range))
        });
        serde_json::to_string(&target).map_err(|e| e.to_string())
    }

    /// Only the current tab crosses the worker boundary. Convert the
    /// ordered, disjoint UTF-8 spans in a single pass for textarea indices.
    pub fn highlight(&self, text: &str) -> Result<String, String> {
        let lib = yu_core::effect::nominal::syntax::Prelude::standard()
            .map_err(|e| format!("{:?}", e.cause))?;
        let mut byte = 0;
        let mut unit = 0;
        let spans = lib
            .editor_tokens(text.into())
            .into_iter()
            .map(|t| {
                let start = unit + text[byte..t.range.start].encode_utf16().count();
                unit = start + text[t.range.clone()].encode_utf16().count();
                byte = t.range.end;
                (start, unit, t.kind)
            })
            .collect::<Vec<_>>();
        serde_json::to_string(&spans).map_err(|e| e.to_string())
    }

    #[wasm_bindgen(constructor)]
    pub fn new(
        symbols: &str,
        math: Vec<u8>,
        regular: Vec<u8>,
        bold: Vec<u8>,
    ) -> Result<Preview, String> {
        let table = measure::table(&math, symbols, true)?;
        let mut arguments = vec!["--flow".into(), symbols.to_owned()];
        arguments.extend(table.values().map(|n| n.to_string()));
        Ok(Self {
            compiler: initial_editor(),
            citations: Default::default(),
            lines: LineCache::default(),
            fonts: [regular.into(), bold.into(), math.into()],
            tables: Rc::new([table]),
            arguments,
        })
    }

    /// Compare a full build with an incremental one using the same fonts.
    pub fn reset(&mut self) {
        self.compiler = editor();
        self.citations = Default::default();
        self.lines = LineCache::default();
    }

    /// Only newly seen outlines cross the Wasm boundary.
    pub fn outline(&self, key: u32) -> Result<String, String> {
        canvas::outline(&self.fonts, key)
    }

    pub fn attachment(&self, name: &str, text: &str) -> Option<String> {
        serde_json::to_string(&bibliography::attachment::scan(name, text)?).ok()
    }

    pub fn citation_key(&self, file: &str, cursor: usize) -> Option<String> {
        self.citations
            .at(Path::new(file), cursor)
            .map(|(key, _)| key.to_owned())
    }

    pub fn citation(&self, file: &str, cursor: usize, complete: bool) -> Option<String> {
        self.citations.query(Path::new(file), cursor, complete)
    }

    pub fn build(&mut self, json: &str, english: Option<bool>) -> Result<Proof, JsValue> {
        let english = english.unwrap_or(false);
        self.citations = Default::default();
        let start = now();
        let files: HashMap<PathBuf, Arc<str>> =
            serde_json::from_str(json).map_err(|e| e.to_string())?;
        let entry = Path::new("main.yu");
        let source = files.get(entry).ok_or("missing main.yu")?;
        let mut literals = BTreeSet::new();
        let (script, reused) = self
            .compiler
            .compile_with_sources(source.clone(), &files, |s| {
                literals.insert(s.to_owned());
            })
            .map_err(|e| {
                let path = e.source.as_deref().unwrap_or(entry);
                let Some(file) = files.get(path).filter(|s| s.get(e.range.clone()).is_some())
                else {
                    return JsValue::from_str(&format!(
                        "{}:{}..{}  {:?}",
                        path.display(),
                        e.range.start,
                        e.range.end,
                        e.cause
                    ));
                };
                let message = match e.cause {
                    Cause::Unknown(name) if english => format!("Unknown name “{name}”"),
                    Cause::Duplicate(name) if english => format!("Duplicate name “{name}”"),
                    Cause::Ambiguous(name) if english => format!("Ambiguous name “{name}”"),
                    Cause::Unknown(name) => format!("「{name}」という名前が見つかりません"),
                    Cause::Duplicate(name) => format!("「{name}」が重複しています"),
                    Cause::Ambiguous(name) => format!("「{name}」の候補が複数あります"),
                    cause => format!("{cause:?}"),
                };
                diagnostic(&message, path, file, e.range)
            })?;
        let compiled = now();
        let bodies = &self.fonts[..2];
        // The font table is fixed. Only literal math text needs a per-build prefix.
        let mut args = std::borrow::Cow::Borrowed(&self.arguments);
        let texts = if literals.is_empty() {
            texts::Texts::default()
        } else {
            texts::Texts::prepare(bodies.iter().map(AsRef::as_ref), args.to_mut(), literals)
        };
        let mut out = Vec::new();
        let mut location = None;
        let (_, boxes) = script
            .run_with_resource_diagnostics(
                &mut out,
                65_536,
                Host::Native,
                &args,
                |name| {
                    files
                        .get(Path::new(name))
                        .cloned()
                        .ok_or_else(|| format!("missing manuscript resource {name:?}"))
                },
                |name, input, range| {
                    // A manuscript handler can answer a request for an existing
                    // attachment with its own text, even an identical string.
                    if let Some((path, file)) = files.get_key_value(Path::new(name))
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
                _ => JsValue::from_str(&format!("run: {e:?}")),
            })?;
        let ran = now();
        let commands = self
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
                    return JsValue::from_str(&error.message);
                };
                let message = match error.missing {
                    Some(key) if english => format!("No bibliography entry for “{key}”"),
                    Some(key) => format!("参考文献に「{key}」が見つかりません"),
                    None => error.message,
                };
                diagnostic(&message, path, text, range)
            })?;
        let mut sites = origins::Origins::new(true, script.render_sources().to_vec());
        let (mut scene, paragraphs, labels) = scene::Scene::flow_observed(
            &commands,
            &self.tables[..],
            1_000_000,
            Some((source, &mut sites)),
            &texts,
        )?;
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
        let pages = mixed::layout_book_deferred(
            &paragraphs,
            bodies,
            &book,
            2.,
            1_000_000,
            canvas::Sheets::new(&scene, &self.tables[0], &texts, &mut print),
            BookTrace {
                phase: &mut |_| {},
                placements: Some(&mut |p| {
                    // layout_book visits pages in order. Pages without
                    // placements share their successor's start.
                    if starts.len() <= p.page {
                        starts.resize(p.page + 1, entries.len());
                    }
                    let anchor = paragraphs[p.paragraph].bottom_at;
                    sites.project(p, anchor, &mut entries)
                }),
            },
            Some(&mut self.lines),
            Some(labels.deferred(&boxes)),
        )
        .map_err(|e| match e {
            yu_core::typeset::pdf::Error::Deferred(msg) => msg,
            _ => format!("layout: {e:?}"),
        })?;
        starts.resize(pages.len() + 1, entries.len());
        let frame = Frame {
            width: book.settings.width,
            height: book.settings.height,
            count: pages.len(),
            reused,
            paragraphs: self.lines.reused_paragraphs(),
            columns: script.reused_columns(),
            compile: compiled - start,
            execute: ran - compiled,
            layout: now() - ran,
        };
        Ok(Proof {
            frame,
            edition: print::Edition {
                pages: print,
                scene,
                texts,
                fonts: self.fonts.clone(),
                tables: self.tables.clone(),
            },
            pages,
            entries,
            starts,
        })
    }
}
