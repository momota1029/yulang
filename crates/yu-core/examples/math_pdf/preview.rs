//! In-memory Wasm entry for the local preview. The worker owns the fonts,
//! one successful image and a single generation of paragraph measurements.
#![cfg(target_arch = "wasm32")]
mod bibliography;
mod canvas;
mod measure;
mod origins;
mod outline;
mod painter;
mod panels;
#[cfg(feature = "preview-cache")]
mod preview_cache;
mod print;
#[allow(dead_code)] // standalone proof sheets
mod scene;
mod spelling;
mod texts;

mod proof;
use proof::Problem;
pub use proof::{Preview, Proof};
use std::{
    collections::{BTreeSet, HashMap},
    path::{Path, PathBuf},
    sync::Arc,
};
use wasm_bindgen::prelude::*;
use yu_core::effect::nominal::syntax::script::ManuscriptSession;
use yu_core::typeset::pdf::mixed::LineCache;

#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(js_namespace = performance, js_name = now)]
    fn now() -> f64;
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

#[wasm_bindgen]
pub fn editor_version() -> u32 {
    yumark_editor::protocol::VERSION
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
                .is_some_and(|prefix| prefix.ends_with('.'))
        {
            let names = lib
                .editor_methods(entry, path, text, Some(&sources), offset, "")
                .into_iter()
                .map(|member| (member.name, member.ty))
                .collect::<Vec<_>>();
            return serde_json::to_string(&names).map_err(|e| e.to_string());
        }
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
            .iter()
            .flat_map(|t| t.paint())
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
        Self::open("main.yu", initial_editor(), symbols, math, regular, bold)
    }

    /// Compare a full build with an incremental one using the same fonts.
    pub fn reset(&mut self) {
        self.compiler = editor();
        self.citations = Default::default();
        self.lines = LineCache::default();
    }

    /// Only newly seen outlines cross the Wasm boundary.
    pub fn outline(&self, key: u32) -> Result<String, String> {
        self.glyph(key)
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
        let files = serde_json::from_str(json).map_err(|e| e.to_string())?;
        self.compose(&files, english)
            .map_err(|problem| match problem {
                Problem::Message(message) => JsValue::from_str(&message),
                Problem::Located(message, path, start, end, line) => JsValue::from(vec![
                    JsValue::from_str(&message),
                    JsValue::from_str(&path.to_string_lossy()),
                    (start as u32).into(),
                    (end as u32).into(),
                    (line as u32).into(),
                ]),
            })
    }
}
