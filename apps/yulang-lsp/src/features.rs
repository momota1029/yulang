use crate::positions::Lines;
use lsp_types::{Position, Url};
use serde_json::{Value, json};
use yu_core::effect::nominal::syntax::script::editor::{Analysis, File};

pub const LEGEND: &[&str] = &[
    "namespace",
    "type",
    "parameter",
    "variable",
    "property",
    "function",
    "keyword",
    "comment",
    "string",
    "number",
    "regexp",
    "operator",
    "label",
];

pub fn query(
    snapshot: &Analysis,
    file_id: usize,
    method: &str,
    params: &Value,
    current_target: impl Fn(&Url, &str) -> bool,
) -> Option<Value> {
    let file = &snapshot.files[file_id];
    let lines = Lines::new(&file.text);
    if method == "textDocument/semanticTokens/full" {
        return Some(semantic_tokens(file, &lines));
    }
    let position: Position = serde_json::from_value(params.get("position")?.clone()).ok()?;
    let offset = lines.byte(position)?;
    if method == "textDocument/completion" {
        let mut visible = std::collections::BTreeMap::new();
        let prefix = file.text[..offset]
            .rsplit(|c: char| !c.is_alphanumeric() && c != '_')
            .next()?;
        let start = offset - prefix.len();
        // Complete the whole identifier at an interior cursor. Restrict
        // the edit to the current single-line word, never the following
        // punctuation, a string or a manuscript's prose.
        let end = file
            .token_at(offset)
            .filter(|token| token.range.start == start && token.range.end > offset)
            .filter(|token| !matches!(token.kind, "string" | "comment" | "number"))
            .filter(|token| {
                file.text[token.range.clone()]
                    .chars()
                    .all(|c| c.is_alphanumeric() || c == '_')
            })
            .map_or(offset, |token| token.range.end);
        let range = lines.range(&(start..end));
        let before = &file.text[..start];
        if before.ends_with("::") || before.ends_with('\\') || before.ends_with("]:") {
            let lib = yu_core::effect::nominal::syntax::Prelude::standard().ok()?;
            let items = lib
                .editor_members(&file.path, &file.text, None, start)
                .into_iter()
                .filter(|name| name.starts_with(prefix))
                .map(|name| json!({"label":name, "textEdit":{"range":range, "newText":name}}))
                .collect::<Vec<_>>();
            return Some(json!({"isIncomplete":false, "items":items}));
        }
        for symbol in &snapshot.symbols {
            if symbol.file == file_id
                && symbol.scope.start <= offset
                && offset <= symbol.scope.end
                && symbol.name.starts_with(prefix)
            {
                let entry = visible.entry(&symbol.name).or_insert(symbol);
                if symbol.scope.start >= entry.scope.start {
                    *entry = symbol;
                }
            }
        }
        let items = visible
            .values()
            .map(|s| {
                let kind = match s.kind {
                    "function" => 3,
                    "type" => 7,
                    "namespace" => 9,
                    "label" => 18,
                    _ => 6,
                };
                json!({"label":s.name,"kind":kind,"detail":s.ty.as_deref().unwrap_or(s.kind),
                       "textEdit":{"range":range,"newText":s.name}})
            })
            .collect::<Vec<_>>();
        return Some(json!({"isIncomplete":false,"items":items}));
    }
    let token = file.token_at(offset)?;
    let s = &snapshot.symbols[token.symbol?];
    match method {
        "textDocument/hover" => {
            let value = format!("{}: {}", s.name, s.ty.as_deref().unwrap_or(s.kind));
            Some(
                json!({"range":lines.range(&token.range),"contents":{"kind":"plaintext","value":value}}),
            )
        }
        "textDocument/definition" => {
            let target = &snapshot.files[s.file];
            let uri = Url::from_file_path(&target.path).ok()?;
            if s.file != file_id && !current_target(&uri, &target.text) {
                return None;
            }
            Some(json!({"uri":uri,"range":Lines::new(&target.text).range(&s.range)}))
        }
        _ => None,
    }
}

fn semantic_tokens(file: &File, lines: &Lines<'_>) -> Value {
    let mut data = Vec::new();
    let mut previous = Position::default();
    // Tokens are in source order. Advance only across the gap and the
    // current token, even for long strings with many escapes on one line.
    let mut byte = 0;
    let mut at = Position::default();
    for token in &file.tokens {
        let Some(kind) = LEGEND.iter().position(|&k| k == token.kind) else {
            continue;
        };
        for part in file.text[byte..token.range.end].split_inclusive(['\n', '\r']) {
            let start = token.range.start.max(byte);
            let end = byte + part.trim_end_matches(['\n', '\r']).len();
            if start < end {
                let col = at.character + file.text[byte..start].encode_utf16().count() as u32;
                let width = file.text[start..end].encode_utf16().count() as u32;
                let delta = at.line - previous.line;
                let dx = if delta == 0 {
                    col - previous.character
                } else {
                    col
                };
                data.extend([delta, dx, width, kind as u32, token.declaration as u32]);
                previous = Position::new(at.line, col);
            }
            byte += part.len();
            at = if byte > end {
                lines.position(byte)
            } else {
                Position::new(at.line, at.character + part.encode_utf16().count() as u32)
            };
        }
    }
    json!({"data":data})
}
