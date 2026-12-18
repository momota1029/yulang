mod references;

use crate::{features, positions};
use lsp_types::{DidChangeTextDocumentParams, DidOpenTextDocumentParams, Url};
use serde_json::{Value, json};
use std::{collections::BTreeMap, sync::Arc};
use yu_core::effect::nominal::syntax::{Prelude, script::editor::Analysis};

#[derive(Default)]
pub struct Workspace {
    open: BTreeMap<Url, Document>,
    published: BTreeMap<Url, Value>,
}

struct Document {
    version: i32,
    source: Arc<str>,
    analysis: Analysis,
    attachment: bool,
}

impl Workspace {
    pub fn query(&self, method: &str, params: &Value) -> Option<Value> {
        let uri = uri(params)?;
        let doc = self.open.get(&uri)?;
        let file = &doc.analysis.files[0];
        let lines = positions::Lines::new(&file.text);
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
        features::query(&doc.analysis, 0, method, offset, &lines, |target, saved| {
            self.current(target, saved)
        })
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
                let Some(doc) = self.open.get(&uri) else {
                    return Vec::new();
                };
                let Ok(p) = serde_json::from_value::<DidChangeTextDocumentParams>(params.clone())
                else {
                    return Vec::new();
                };
                if p.text_document.version <= doc.version {
                    return Vec::new();
                }
                let Some(text) = positions::edit(&doc.source, p.content_changes) else {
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
                self.open.remove(&uri);
                return self.diagnostics(Some(&uri));
            }
            _ => return Vec::new(),
        };
        let attached = Analysis::attachment(&path, source.clone());
        if method == "textDocument/didSave" && attached.is_none() {
            // Each analysis already lists transitive files in loader order.
            // A saved child can move a definition or change what the parent
            // accepts without changing the parent's own document version.
            for (parent, doc) in &mut self.open {
                if parent == &uri {
                    continue;
                }
                let files = &doc.analysis.files;
                if files.iter().skip(1).any(|file| file.path == path) {
                    doc.analysis = Prelude::standard().expect("standard prelude").analyze(
                        &files[0].path,
                        doc.source.clone(),
                        None,
                    );
                }
            }
        }
        let attachment = attached.is_some();
        let analysis = attached.unwrap_or_else(|| {
            Prelude::standard()
                .expect("standard prelude")
                .analyze(&path, source.clone(), None)
        });
        self.open.insert(
            uri,
            Document {
                source,
                version,
                analysis,
                attachment,
            },
        );
        self.diagnostics(None)
    }

    fn diagnostics(&mut self, closed: Option<&Url>) -> Vec<Value> {
        let mut messages = BTreeMap::new();
        for (uri, doc) in &self.open {
            for (id, file) in doc.analysis.files.iter().enumerate() {
                let (target, version) = if id == 0 {
                    (uri.clone(), Some(doc.version))
                } else {
                    // Never attach offsets for a saved dependency to a
                    // different, unsaved buffer. A closed dependency can
                    // still have a diagnostic in a parent compilation.
                    let Ok(target) = Url::from_file_path(&file.path) else {
                        continue;
                    };
                    if file.problems.is_empty()
                        || self.open.contains_key(&target)
                        || Some(&target) == closed
                    {
                        continue;
                    }
                    (target, None)
                };
                let ranges = positions::ranges(&file.text, file.problems.iter().map(|p| &p.range));
                let problems = file
                    .problems
                    .iter()
                    .zip(ranges)
                    .map(|(problem, range)| {
                        json!({
                            "range": range,
                            "severity": 1,
                            "source": "yulang",
                            "message": problem.message,
                        })
                    })
                    .collect();
                let event = publish(&target, version, problems);
                messages.insert(target, event);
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
