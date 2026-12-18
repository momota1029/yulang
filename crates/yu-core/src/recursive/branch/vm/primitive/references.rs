//! Private input codec for std::mark. Neither citation order nor the printed
//! form belongs here. The VM passes one immutable string per source entry.
use biblatex::{Bibliography, ChunksExt, Date, DateValue, Person, RawBibliography, RawChunk};
use std::collections::{HashMap, HashSet};

const FIELDS: [&str; 12] = [
    "title",
    "year",
    "journal",
    "booktitle",
    "volume",
    "number",
    "pages",
    "publisher",
    "doi",
    "url",
    "edition",
    "note",
];

pub(super) fn rows(path: &str, source: &str) -> Result<Vec<String>, String> {
    let ext = path
        .rsplit_once('.')
        .map(|(_, ext)| ext.to_ascii_lowercase());
    match ext.as_deref() {
        Some("bib") => bib(source),
        Some("toml") => tables(source),
        _ => Err("expected a .bib or .toml file".into()),
    }
    .map_err(|e| format!("{path}: {e}"))
}

// Author names and values occupy a single printed line. After normalization,
// LF can separate names and a lone LF can represent an absent optional field.
// In particular a present empty string never selects the formatter's default.
fn line(value: &str) -> String {
    value.replace(['\t', '\r', '\n'], " ")
}

fn row(
    key: &str,
    kind: &str,
    authors: Vec<String>,
    get: impl Fn(&str) -> Result<Option<String>, String>,
) -> Result<String, String> {
    if key.is_empty() || key.contains(['\t', '\r', '\n']) {
        return Err(format!("invalid bibliography key {key:?}"));
    }
    if authors.iter().any(|a| a.trim().is_empty()) {
        return Err(format!("empty author for {key:?}"));
    }
    let mut record = vec![
        key.to_owned(),
        line(kind),
        authors
            .iter()
            .map(|s| line(s))
            .collect::<Vec<_>>()
            .join("\n"),
    ];
    for field in FIELDS {
        record.push(get(field)?.map_or_else(|| "\n".to_owned(), |s| line(&s)));
    }
    Ok(record.join("\t"))
}

fn tables(source: &str) -> Result<Vec<String>, String> {
    let root = source.parse::<toml::Table>().map_err(|e| e.to_string())?;
    root.iter()
        .map(|(key, item)| {
            let table = item
                .as_table()
                .ok_or_else(|| format!("expected a table for {key:?}"))?;
            let invalid = |field: &str| format!("invalid bibliography field [{key}].{field}");
            let kind = match table.get("kind") {
                None => "misc",
                Some(v) => v.as_str().ok_or_else(|| invalid("kind"))?,
            };
            let mut authors = vec![];
            if let Some(v) = table.get("authors") {
                for name in v.as_array().ok_or_else(|| invalid("authors"))? {
                    authors.push(name.as_str().ok_or_else(|| invalid("authors"))?.to_owned());
                }
            }
            row(key, kind, authors, |name| match table.get(name) {
                None => Ok(None),
                Some(toml::Value::String(s)) => Ok(Some(s.clone())),
                Some(toml::Value::Integer(n)) => Ok(Some(n.to_string())),
                _ => Err(invalid(name)),
            })
        })
        .collect()
}

fn bib(source: &str) -> Result<Vec<String>, String> {
    let raw = RawBibliography::parse(source).map_err(|e| e.to_string())?;
    let kinds: Vec<_> = raw
        .entries
        .iter()
        .map(|item| item.v.kind.v.to_ascii_lowercase())
        .collect();
    check_expansion(&raw)?;
    let db = Bibliography::from_raw(raw).map_err(|e| e.to_string())?;
    db.iter()
        .zip(kinds)
        .filter(|(_, kind)| kind != "xdata")
        .map(|(item, kind)| {
            let authors = match item.get("author") {
                Some(names) => names
                    .parse::<Vec<Person>>()
                    .map_err(|e| format!("author for {:?}: {e}", item.key))?
                    .into_iter()
                    .map(|person| person.to_string())
                    .collect(),
                None => vec![],
            };
            row(&item.key, &kind, authors, |name| {
                let chunks = item.get(name).or_else(|| match name {
                    "journal" => item.get("journaltitle"),
                    "number" => item.get("issue"),
                    _ => None,
                });
                // A year inherited through crossref can arrive as a date.
                // Preserve literal years (including empty ones) when present.
                if name == "year"
                    && chunks.is_none()
                    && let Ok(Date {
                        value: DateValue::At(date),
                        ..
                    }) = item.get_as::<Date>("date")
                {
                    return Ok(Some(date.year.to_string()));
                }
                Ok(chunks.map(|cs| cs.format_verbatim()))
            })
        })
        .collect()
}

// biblatex resolves both abbreviations and parent entries recursively. Check
// the actual expansion graph before calling it, including names obtained by
// concatenation. A bad editing revision must not overflow the Wasm stack.
fn check_expansion(raw: &RawBibliography<'_>) -> Result<(), String> {
    let defs: HashMap<_, _> = raw
        .abbreviations
        .iter()
        .map(|p| (p.key.v, &p.value.v))
        .collect();
    let mut parents = false;
    let mut remaining = 1_000_000usize;
    for item in &raw.entries {
        let mut names = HashSet::new();
        for pair in &item.v.fields {
            let name = pair.key.v.to_ascii_lowercase();
            parents |= matches!(name.as_str(), "crossref" | "xdata");
            if !names.insert(name.clone()) {
                return Err(format!(
                    "duplicate field {name} for {:?} at {:?}",
                    item.v.key.v, pair.key.span
                ));
            }
            let mut todo = vec![(&pair.value.v, 0)];
            while let Some((chunks, depth)) = todo.pop() {
                if depth > 32 || remaining < chunks.len() {
                    return Err(format!(
                        "cyclic or excessive abbreviation for {:?}",
                        item.v.key.v
                    ));
                }
                remaining -= chunks.len();
                for chunk in chunks {
                    if let RawChunk::Abbreviation(s) = chunk.v
                        && let Some(field) = defs.get(s)
                    {
                        todo.push((*field, depth + 1));
                    }
                }
            }
        }
    }
    if !parents {
        return Ok(());
    }
    // Resolve just the names as ordinary non-verbatim fields. Keep ids so
    // aliases have exactly the same meaning as in the final bibliography.
    let mut links = raw.clone();
    for item in &mut links.entries {
        item.v.fields.retain_mut(|field| {
            field.key.v = match field.key.v.to_ascii_lowercase().as_str() {
                "crossref" => "parent",
                "xdata" => "parents",
                "ids" => "ids",
                _ => return false,
            };
            true
        });
    }
    let db = Bibliography::from_raw(links).map_err(|e| e.to_string())?;
    for item in db.iter() {
        let mut todo = vec![(item, 0)];
        while let Some((entry, depth)) = todo.pop() {
            if depth > 32 || remaining == 0 {
                return Err(format!("cyclic or excessive crossref for {:?}", item.key));
            }
            remaining -= 1;
            let mut names = Vec::new();
            if let Some(field) = entry.get("parent") {
                names.push(field.parse::<String>().map_err(|e| e.to_string())?);
            }
            if let Some(field) = entry.get("parents") {
                names.extend(field.parse::<Vec<String>>().map_err(|e| e.to_string())?);
            }
            for name in names {
                let parent = db
                    .get(&name)
                    .ok_or_else(|| format!("missing parent {name:?} for {:?}", entry.key))?;
                todo.push((parent, depth + 1));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::rows;

    #[test]
    fn both_inputs_preserve_order_and_distinguish_absence_from_empty_text() {
        let bib = rows(
            "refs.bib",
            r#"@string{j = "年報"}
            @article{z, author = {Aoyama, Ken and {研究会}}, title = {The {VM}},
            journal = j # " 別冊", year = 2026, doi = {}}
            @misc{a, title={題}}"#,
        )
        .unwrap();
        let toml = rows(
            "文献.toml",
            r#"[z]
kind = "article"
authors = ["Ken Aoyama", "研究会"]
title = "The VM"
journal = "年報 別冊"
year = 2026
doi = ""
[a]
title = "題""#,
        )
        .unwrap();
        assert_eq!(bib, toml);
        assert_eq!(bib.len(), 2);
        assert_eq!(
            &bib[0].split('\t').take(6).collect::<Vec<_>>(),
            &[
                "z",
                "article",
                "Ken Aoyama\n研究会",
                "The VM",
                "2026",
                "年報 別冊"
            ]
        );
        assert_eq!(bib[0].split('\t').nth(11), Some(""));
        assert_eq!(bib[1].split('\t').nth(11), Some("\n"));
    }

    #[test]
    fn bibtex_crossrefs_supply_parent_metadata() {
        let rows = rows(
            "refs.bib",
            r#"@inproceedings{paper, title={Paper}, crossref="book"}
            @proceedings{book, title={Collected Works}, year=2020}"#,
        )
        .unwrap();
        let fields: Vec<_> = rows[0].split('\t').collect();
        assert_eq!(
            (fields[3], fields[4], fields[6]),
            ("Paper", "2020", "Collected Works")
        );
    }

    #[test]
    fn invalid_fields_and_cyclic_expansions_return_the_input_name() {
        for (name, text, reason) in [
            ("refs.bib", "@article{key,title={A}", ""),
            (
                "refs.bib",
                "@book{x,title={A},TITLE={B}}",
                "duplicate field",
            ),
            (
                "refs.bib",
                "@string{a=b}@string{b=a}@article{x,title=a}",
                "cyclic",
            ),
            ("refs.bib", "@misc{x,crossref={x}}", "cyclic"),
            ("refs.bib", "@misc{x,crossref={missing}}", "missing parent"),
            ("refs.bib", "@misc{x,title={A}}@misc{x,title={B}}", "x"),
            ("refs.toml", "[a]\nauthors=[0]", "[a].authors"),
            ("refs.toml", "[a]\nyear = []", "[a].year"),
            ("refs.toml", "[a]\n[a]", ""),
            ("refs.txt", "", ".toml"),
        ] {
            let err = rows(name, text).unwrap_err();
            assert!(
                err.starts_with(name) && err.contains(reason),
                "{text} {err}"
            );
        }
    }
}
