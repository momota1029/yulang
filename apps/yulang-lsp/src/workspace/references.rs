//! References are a read-only query over the last accepted revisions.
//! Key matches are syntactic: a handler may supply a different catalogue.
use super::{Document, Workspace, positions};
use lsp_types::Url;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

impl Document {
    pub(super) fn citation(&self, offset: usize) -> Option<(&str, &Range<usize>)> {
        let file = &self.analysis.files[0];
        if self.attachment {
            let symbol = &self.analysis.symbols[file.token_at(offset)?.symbol?];
            return Some((&symbol.name, &symbol.range));
        }
        let range = file.citation_at(offset)?;
        Some((&file.text[range.clone()], range))
    }
}

impl Workspace {
    // Never choose an attachment as the resolved runtime origin of a key.
    // Only files explicitly opened alongside this source contribute.
    pub(super) fn bibliography(
        &self,
        doc: &Document,
        method: &str,
        (key, range): (&str, &Range<usize>),
        lines: &positions::Lines<'_>,
        offset: usize,
        declarations: bool,
    ) -> Option<Value> {
        let directory = doc.analysis.files[0].path.parent();
        let nearby = self
            .open
            .iter()
            .filter(|(_, other)| other.analysis.files[0].path.parent() == directory);
        match method {
            "textDocument/completion" if !doc.attachment => {
                let prefix = &doc.source[range.start..offset];
                let edit = lines.range(range);
                let mut names = BTreeMap::<&str, BTreeSet<&str>>::new();
                for (_, other) in nearby.filter(|(_, other)| other.attachment) {
                    let file = &other.analysis.files[0];
                    let path = file.path.file_name()?.to_str()?;
                    for symbol in &other.analysis.symbols {
                        let name = symbol.name.as_str();
                        if name.starts_with(prefix)
                            && !name.is_empty()
                            && !name.contains(['"', '\\', '%'])
                            && !name.chars().any(char::is_control)
                        {
                            names.entry(name).or_default().insert(path);
                        }
                    }
                }
                let items = names
                    .into_iter()
                    .map(|(name, paths)| {
                        let detail = paths.into_iter().collect::<Vec<_>>().join("、");
                        json!({"label":name,"kind":18,"detail":detail,
                        "textEdit":{"newText":name, "range":edit}})
                    })
                    .collect::<Vec<_>>();
                Some(json!({"isIncomplete":false,"items":items}))
            }
            "textDocument/hover" if !key.is_empty() => {
                let mut matches = Vec::new();
                for (_, other) in nearby.filter(|(_, other)| other.attachment) {
                    if other.analysis.symbols.iter().any(|s| s.name == key) {
                        matches.push(other.analysis.files[0].path.file_name()?.to_str()?);
                    }
                }
                if matches.is_empty() {
                    return None;
                }
                let value = format!(
                    "文献キー「{key}」\n開いている同名の項目　{}",
                    matches.join("、")
                );
                Some(
                    json!({"range":lines.range(range),"contents":{"kind":"plaintext","value":value}}),
                )
            }
            "textDocument/references" if !key.is_empty() => {
                let mut locations = Vec::new();
                for (uri, other) in nearby {
                    let file = &other.analysis.files[0];
                    let ranges: Vec<_> = if other.attachment {
                        if !declarations {
                            continue;
                        }
                        other
                            .analysis
                            .symbols
                            .iter()
                            .filter(|s| s.name == key)
                            .map(|s| &s.range)
                            .collect()
                    } else {
                        file.citations()
                            .filter(|r| &file.text[(*r).clone()] == key)
                            .collect()
                    };
                    push(&mut locations, uri, &file.text, ranges.into_iter());
                }
                Some(Value::Array(locations))
            }
            _ => None,
        }
    }

    // The same source can be a dependency of several open roots. Compare
    // declaration identities only against matching texts, then deduplicate
    // the token spans before converting them to UTF-16.
    pub(super) fn references(
        &self,
        doc: &Document,
        offset: usize,
        declarations: bool,
    ) -> Option<Value> {
        let index = &doc.analysis;
        let target = &index.symbols[index.files[0].token_at(offset)?.symbol?];
        let definition = &index.files[target.file];
        let target_uri = Url::from_file_path(&definition.path).ok()?;
        if !self.current(&target_uri, &definition.text) {
            return None;
        }
        let mut found = BTreeMap::new();
        for other in self.open.values().filter(|other| !other.attachment) {
            let index = &other.analysis;
            let Some((id, file)) = index
                .files
                .iter()
                .enumerate()
                .find(|(_, f)| f.path == definition.path && f.text == definition.text)
            else {
                continue;
            };
            let Some(symbol) = file.token_at(target.range.start).and_then(|t| t.symbol) else {
                continue;
            };
            let s = &index.symbols[symbol];
            if s.file != id || s.range != target.range || s.name != target.name {
                continue;
            }
            for file in &index.files {
                let Ok(uri) = Url::from_file_path(&file.path) else {
                    continue;
                };
                if !self.current(&uri, &file.text) {
                    continue;
                }
                let (text, hits) = found
                    .entry(uri)
                    .or_insert_with(|| (&file.text, BTreeMap::new()));
                if *text != &file.text {
                    continue;
                }
                for token in &file.tokens {
                    if token.symbol == Some(symbol) && (declarations || !token.declaration) {
                        hits.insert(token.range.start, &token.range);
                    }
                }
            }
        }
        let mut locations = Vec::new();
        for (uri, (text, hits)) in found {
            push(&mut locations, &uri, text, hits.values().copied());
        }
        Some(Value::Array(locations))
    }
}

fn push<'r>(
    locations: &mut Vec<Value>,
    uri: &Url,
    text: &str,
    spans: impl ExactSizeIterator<Item = &'r Range<usize>> + Clone,
) {
    locations.extend(
        positions::ranges(text, spans)
            .into_iter()
            .map(|range| json!({"uri":uri,"range":range})),
    );
}
