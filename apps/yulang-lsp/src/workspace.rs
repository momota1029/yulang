mod references;

use crate::{features, positions};
use lsp_types::{DidChangeTextDocumentParams, DidOpenTextDocumentParams, Url};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, HashMap},
    sync::Arc,
};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::editor::{Analysis, Session},
};

#[derive(Default)]
pub struct Workspace {
    pub hierarchical_symbols: bool,
    open: BTreeMap<Url, Document>,
    // TeX belongs to the other editor. Its saved state is required for
    // synchronization, but it never enters the Yulang analyzer.
    tex: BTreeMap<Url, (Arc<str>, i32)>,
    published: BTreeMap<Url, Value>,
    // Keep the exact snapshots used for chapter diagnostics until an edit.
    overlays: BTreeMap<Url, Analysis>,
}

struct Document {
    version: i32,
    source: Arc<str>,
    analysis: Analysis,
    session: Session,
    attachment: bool,
}

impl Workspace {
    pub fn buffers(&self) -> impl Iterator<Item = (&Url, &str)> {
        self.open
            .iter()
            .map(|(k, d)| (k, d.source.as_ref()))
            .chain(self.tex.iter().map(|(k, (s, _))| (k, s.as_ref())))
    }
    pub fn query(&self, method: &str, params: &Value) -> Option<Value> {
        let uri = uri(params)?;
        let doc = self.open.get(&uri)?;
        let file = &doc.analysis.files[0];
        let lines = positions::Lines::new(&file.text);
        if method == "textDocument/documentSymbol" {
            return Some(crate::headings::outline(
                file,
                &lines,
                &uri,
                self.hierarchical_symbols,
            ));
        }
        if method == "textDocument/semanticTokens/full" {
            return Some(features::semantic_tokens(file, &lines));
        }
        let pos = serde_json::from_value(params.get("position")?.clone()).ok()?;
        let offset = lines.byte(pos)?;
        let declarations = params["context"]["includeDeclaration"]
            .as_bool()
            .unwrap_or(false);
        if let Some(site) = doc.citation(offset) {
            return self.bibliography(doc, method, site, &lines, offset, declarations);
        }
        if doc.attachment {
            return None;
        }
        if method == "textDocument/references" {
            return self.references(doc, offset, declarations);
        }
        let (analysis, id) = if matches!(method, "textDocument/hover" | "textDocument/completion")
            && doc.analysis.is_manuscript()
        {
            self.chapter(doc).unwrap_or((&doc.analysis, 0))
        } else {
            (&doc.analysis, 0)
        };
        features::query(analysis, id, method, offset, &lines, |target, saved| {
            self.current(target, saved)
        })
    }

    // Use parent imports only when exactly one open manuscript includes
    // this revision. A second possible parent makes the context ambiguous.
    fn chapter(&self, doc: &Document) -> Option<(&Analysis, usize)> {
        let active = &doc.analysis.files[0];
        let mut parents = self.open.iter().filter_map(|(uri, parent)| {
            let book = self.overlays.get(uri).unwrap_or(&parent.analysis);
            if !book.is_manuscript() {
                return None;
            }
            book.files
                .iter()
                .enumerate()
                .skip(1)
                .find(|(_, f)| f.path == active.path && f.text == active.text)
                .map(|(id, _)| (book, id))
        });
        let first = parents.next()?;
        parents.next().is_none().then_some(first)
    }

    fn current(&self, target: &Url, saved: &str) -> bool {
        self.open.get(target).is_none_or(|d| &*d.source == saved)
    }

    pub fn notify(&mut self, method: &str, params: &Value) -> Vec<Value> {
        let Some(uri) = uri(params) else {
            return Vec::new();
        };
        let Some(path) = uri.to_file_path().ok() else {
            return Vec::new();
        };
        let (source, version) = match method {
            "textDocument/didOpen" => {
                let Ok(p) = serde_json::from_value::<DidOpenTextDocumentParams>(params.clone())
                else {
                    return Vec::new();
                };
                (p.text_document.text.into(), p.text_document.version)
            }
            "textDocument/didChange" => {
                let Some((source, version)) = self
                    .open
                    .get(&uri)
                    .map(|doc| (&doc.source, doc.version))
                    .or_else(|| self.tex.get(&uri).map(|(s, v)| (s, *v)))
                else {
                    return Vec::new();
                };
                let Ok(p) = serde_json::from_value::<DidChangeTextDocumentParams>(params.clone())
                else {
                    return Vec::new();
                };
                if p.text_document.version <= version {
                    return Vec::new();
                }
                let Some(text) = positions::edit(source, p.content_changes) else {
                    return Vec::new();
                };
                (text.into(), p.text_document.version)
            }
            "textDocument/didSave" => {
                let Some(doc) = self.open.get(&uri) else {
                    return Vec::new();
                };
                (doc.source.clone(), doc.version)
            }
            "textDocument/didClose" => {
                if self.tex.remove(&uri).is_some() {
                    return Vec::new();
                }
                self.open.remove(&uri);
                return self.diagnostics(Some(&uri));
            }
            _ => return Vec::new(),
        };
        if path.extension().is_some_and(|s| {
            ["tex", "latex", "sty", "cls", "dtx", "ins"]
                .iter()
                .any(|ext| s.eq_ignore_ascii_case(ext))
        }) {
            self.tex.insert(uri, (source, version));
            return Vec::new();
        }
        let attached = Analysis::attachment(&path, source.clone());
        if method == "textDocument/didSave" && attached.is_none() {
            // The loader also probes absent paths. Saving a new file may
            // satisfy a missing import or make a previously unique one ambiguous.
            for (parent, doc) in &mut self.open {
                if parent != &uri && doc.analysis.depends_on_disk_path(&path) {
                    doc.analysis = doc
                        .session
                        .analyze_saved(&doc.analysis.files[0].path, doc.source.clone());
                }
            }
            #[cfg(not(target_family = "wasm"))]
            if let Some(doc) = self.open.get_mut(&uri)
                && doc.session.save_current(&path, &source)
            {
                return self.diagnostics(None);
            }
        }
        let attachment = attached.is_some();
        let mut session = match self.open.get_mut(&uri) {
            Some(doc) if method != "textDocument/didOpen" && !attachment => {
                std::mem::take(&mut doc.session)
            }
            _ => Session::default(),
        };
        let analysis = attached.unwrap_or_else(|| match method {
            "textDocument/didOpen" | "textDocument/didSave" => {
                session.analyze_saved(&path, source.clone())
            }
            _ => session.analyze(&path, source.clone()),
        });
        self.open.insert(
            uri,
            Document {
                source,
                version,
                analysis,
                session,
                attachment,
            },
        );
        self.diagnostics(None)
    }

    // An embedded chapter can rely on the parent's preamble (including
    // emit). Recheck changed chapters in that context without substituting
    // unsaved files into ordinary module or navigation queries.
    fn manuscript_overlays(&self) -> BTreeMap<Url, Analysis> {
        let mut overlays = BTreeMap::new();
        for (uri, doc) in &self.open {
            if !doc.analysis.is_manuscript() {
                continue;
            }
            let files = &doc.analysis.files;
            let changes = files.iter().skip(1).filter_map(|file| {
                let child = self.open.get(&Url::from_file_path(&file.path).ok()?)?;
                (child.analysis.is_manuscript() && file.text != child.source)
                    .then(|| (file.path.clone(), child.source.clone()))
            });
            let mut changes = changes.peekable();
            if changes.peek().is_none() {
                continue;
            }
            let mut sources: HashMap<_, _> = files
                .iter()
                .map(|file| (file.path.clone(), file.text.clone()))
                .collect();
            sources.extend(changes);
            let analysis = Prelude::standard().expect("standard prelude").analyze(
                &files[0].path,
                doc.source.clone(),
                Some(&sources),
            );
            overlays.insert(uri.clone(), analysis);
        }
        overlays
    }

    fn diagnostics(&mut self, closed: Option<&Url>) -> Vec<Value> {
        let mut messages = BTreeMap::new();
        self.overlays = self.manuscript_overlays();
        let mut chapters = BTreeMap::new();
        for (uri, doc) in &self.open {
            let analysis = self.overlays.get(uri).unwrap_or(&doc.analysis);
            for (id, file) in analysis.files.iter().enumerate() {
                let (target, version) = if id == 0 {
                    (uri.clone(), Some(doc.version))
                } else {
                    // Never attach offsets for a saved dependency to a
                    // different, unsaved buffer. A closed dependency can
                    // still have a diagnostic in a parent compilation.
                    let Ok(target) = Url::from_file_path(&file.path) else {
                        continue;
                    };
                    if analysis.is_manuscript()
                        && let Some(child) = self.open.get(&target)
                        && child.analysis.is_manuscript()
                        && child.source == file.text
                    {
                        // Keep the standalone result if the parent is ambiguous.
                        chapters
                            .entry(target)
                            .and_modify(|v| *v = None)
                            .or_insert(Some(file));
                        continue;
                    }
                    if file.problems.is_empty()
                        || self.open.contains_key(&target)
                        || Some(&target) == closed
                    {
                        continue;
                    }
                    (target, None)
                };
                let event = publish(&target, version, problems(file));
                messages.insert(target, event);
            }
        }
        for (uri, chapter) in chapters {
            if let Some(file) = chapter {
                let event = publish(&uri, Some(self.open[&uri].version), problems(file));
                messages.insert(uri, event);
            }
        }
        let mut events = Vec::new();
        for uri in self.published.keys() {
            if !messages.contains_key(uri) {
                events.push(publish(uri, None, Vec::new()));
            }
        }
        for (uri, message) in &messages {
            if self.published.get(uri) != Some(message) {
                events.push(message.clone());
            }
        }
        self.published = messages;
        events
    }
}

fn problems(file: &yu_core::effect::nominal::syntax::script::editor::File) -> Vec<Value> {
    let errors = file.problems.iter().map(|p| (&p.range, &p.message, 1));
    let warnings = file.warnings.iter().map(|w| (&w.range, &w.message, 2));
    let items: Vec<_> = errors.chain(warnings).collect();
    let ranges = positions::ranges(&file.text, items.iter().map(|&(range, ..)| range));
    items
        .iter()
        .zip(ranges)
        .map(|((_, message, severity), range)| {
            json!({
                "range": range,
                "severity": severity,
                "source": "yulang",
                "message": message,
            })
        })
        .collect()
}
fn uri(params: &Value) -> Option<Url> {
    Url::parse(params["textDocument"]["uri"].as_str()?).ok()
}

fn publish(uri: &Url, version: Option<i32>, diagnostics: Vec<Value>) -> Value {
    let mut params = json!({"uri":uri,"diagnostics":diagnostics});
    if let Some(version) = version {
        params["version"] = version.into()
    }
    json!({"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":params})
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_ambiguous_join_has_the_severity_of_a_warning() {
        let source = "struct user_id {raw:int}\ncast(x:user_id): int = x.raw\n\
                      my c = false\nmy x = if c: 1 else: user_id {raw:7}\n";
        let analyze = |text: String| {
            let lib = yu_core::effect::nominal::syntax::Prelude::standard().unwrap();
            problems(
                &lib.analyze("main.yu".as_ref(), text.into(), Some(&Default::default()))
                    .files[0],
            )
        };
        let found = analyze(format!("{source}my y = x\n"));
        assert_eq!(found.len(), 1);
        assert_eq!(found[0]["severity"], 2);
        assert_eq!(
            found[0]["range"],
            json!({"start": {"line": 3, "character": 3}, "end": {"line": 3, "character": 4}})
        );
        let refused = analyze(format!("{source}my n:str = x\n"));
        assert_eq!(refused[0]["severity"], 1);
    }
}
