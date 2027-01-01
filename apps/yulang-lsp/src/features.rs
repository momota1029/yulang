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
    "method",
    "typeParameter",
    "enum",
    "enumMember",
    "event",
    "escape",
    "sigil",
];

pub fn query(
    snapshot: &Analysis,
    file_id: usize,
    method: &str,
    offset: usize,
    lines: &Lines<'_>,
    current_target: impl Fn(&Url, &str) -> bool,
) -> Option<Value> {
    let file = &snapshot.files[file_id];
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
            .filter(|token| !matches!(token.kind, "string" | "escape" | "comment" | "number"))
            .filter(|token| {
                file.text[token.range.clone()]
                    .chars()
                    .all(|c| c.is_alphanumeric() || c == '_')
            })
            .map_or(offset, |token| token.range.end);
        let range = lines.range(&(start..end));
        let before = &file.text[..start];
        let lib = yu_core::effect::nominal::syntax::Prelude::standard().ok()?;
        let sources = (file_id != 0).then(|| {
            snapshot
                .files
                .iter()
                .map(|file| (file.path.clone(), file.text.clone()))
                .collect()
        });
        let entry = &snapshot.files[0].path;
        if before.ends_with('.') {
            let items = lib
                .editor_methods(
                    entry,
                    &file.path,
                    &file.text,
                    sources.as_ref(),
                    start,
                    prefix,
                )
                .into_iter()
                .map(|member| {
                    let kind = if member.field { 5 } else { 2 };
                    json!({
                        "label": member.name, "kind": kind, "detail": member.ty,
                        "textEdit": {"range":range, "newText":member.name}
                    })
                })
                .collect::<Vec<_>>();
            return Some(json!({"isIncomplete":false,"items":items}));
        }
        if before.ends_with("::") || before.ends_with('\\') || before.ends_with("]:") {
            let candidates = if before.ends_with("::") {
                lib.editor_members(&file.path, &file.text, sources.as_ref(), start)
            } else {
                lib.editor_commands(entry, &file.path, &file.text, sources.as_ref(), start)
            };
            let items = candidates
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
        let (imports, fitting) = lib.editor_arguments(
            entry,
            &file.path,
            &file.text,
            sources.as_ref(),
            start,
            prefix,
        );
        let mut items = visible
            .values()
            .map(|s| {
                let kind = match s.kind {
                    "function" => 3,
                    "type" => 7,
                    "enum" => 13,
                    "event" => 23,
                    "typeParameter" => 25,
                    "namespace" => 9,
                    "label" => 18,
                    _ => 6,
                };
                json!({"label":s.name,"kind":kind,"detail":s.ty.as_deref().unwrap_or(s.kind),
                       "textEdit":{"range":range,"newText":s.name}})
            })
            .collect::<Vec<_>>();
        items.extend(
            imports
                .into_iter()
                .filter(|name| name.starts_with(prefix) && !visible.contains_key(name))
                .map(|name| json!({"label":name, "textEdit":{"range":range,"newText":name}})),
        );
        if !fitting.is_empty() {
            for item in &mut items {
                let name = item["label"].as_str()?;
                if let Some(ty) = fitting.get(name) {
                    item["sortText"] = json!(format!("0{name}"));
                    item["detail"] = json!(ty);
                }
            }
            items.sort_by_key(|item| item.get("sortText").is_none());
        }
        return Some(json!({"isIncomplete":false,"items":items}));
    }
    let token = file.token_at(offset)?;
    if method == "textDocument/hover"
        && let Some(ty) = file.selections.get(&token.range.start)
    {
        let value = format!("{}: {}", &file.text[token.range.clone()], ty);
        return Some(
            json!({"range":lines.range(&token.range),"contents":{"kind":"plaintext","value":value}}),
        );
    }
    if method == "textDocument/hover"
        && let Some(value) = snapshot.standard_hover(file_id, token.range.start)
    {
        return Some(
            json!({"range":lines.range(&token.range),"contents":{"kind":"plaintext","value":value}}),
        );
    }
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

pub fn semantic_tokens(file: &File, lines: &Lines<'_>) -> Value {
    let mut data = Vec::new();
    let mut previous = Position::default();
    // Tokens are in source order. Advance only across the gap and the
    // current token, even for long strings with many escapes on one line.
    let mut byte = 0;
    let mut at = Position::default();
    for token in file.tokens.iter().flat_map(|t| t.paint()) {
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

#[test]
fn semantic_colors_keep_utf16_columns_and_declaration_bits() {
    let source = "struct box 'a {value: 'a}\nmy 名前 = \"🦋\"\nsay: [名前].map(\\.show)";
    let lib = yu_core::effect::nominal::syntax::Prelude::standard().unwrap();
    let index = lib.analyze("main.yu".as_ref(), source.into(), Some(&Default::default()));
    let file = &index.files[0];
    let lines = Lines::new(source);
    let result = semantic_tokens(file, &lines);
    let data = result["data"].as_array().unwrap();
    assert_eq!(data.len(), file.tokens.len() * 5);
    let mut pos = Position::default();
    for (item, token) in data.chunks_exact(5).zip(&file.tokens) {
        let word = |i: usize| item[i].as_u64().unwrap() as u32;
        if word(0) != 0 {
            pos.character = 0;
        }
        pos.line += word(0);
        pos.character += word(1);
        assert_eq!(pos, lines.position(token.range.start));
        assert_eq!(
            word(2) as usize,
            source[token.range.clone()].encode_utf16().count()
        );
        assert_eq!(LEGEND[word(3) as usize], token.kind);
        assert_eq!(word(4) == 1, token.declaration);
    }
    assert!(file.tokens.iter().any(|t| t.kind == "method"));
    assert!(
        file.tokens
            .iter()
            .any(|t| t.kind == "typeParameter" && t.declaration)
    );
}

#[test]
fn sigils_and_names_have_separate_utf16_positions() {
    let source = "my $合計 = 1\nsay (\"🦋\", &合計, $合計)";
    let lib = yu_core::effect::nominal::syntax::Prelude::standard().unwrap();
    let index = lib.analyze("main.yu".as_ref(), source.into(), Some(&Default::default()));
    let result = semantic_tokens(&index.files[0], &Lines::new(source));
    let mut pos = Position::default();
    let mut pieces = Vec::new();
    for item in result["data"].as_array().unwrap().chunks_exact(5) {
        let word = |i: usize| item[i].as_u64().unwrap() as u32;
        if word(0) != 0 {
            pos.character = 0;
        }
        pos.line += word(0);
        pos.character += word(1);
        let kind = LEGEND[word(3) as usize];
        if matches!(kind, "sigil" | "variable") {
            pieces.push((pos.line, pos.character, word(2), kind, word(4)));
        }
    }
    assert_eq!(
        pieces,
        [
            (0, 3, 1, "sigil", 0),
            (0, 4, 2, "variable", 1),
            (1, 11, 1, "sigil", 0),
            (1, 12, 2, "variable", 0),
            (1, 16, 1, "sigil", 0),
            (1, 17, 2, "variable", 0),
        ]
    );
}
