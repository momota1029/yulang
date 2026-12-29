//! Private input codec for std::mark. Neither citation order nor the printed
//! form belongs here. The VM passes one immutable string per source entry.
mod details;
pub(super) mod parts;
use biblatex::{Bibliography, ChunksExt, Date, DateValue, Person, RawBibliography, RawChunk};
use std::{
    collections::{HashMap, HashSet},
    ops::Range,
};

#[derive(Debug)]
pub(super) struct Error {
    pub message: String,
    pub span: Option<Range<usize>>,
}

impl Error {
    fn at(message: String, span: Range<usize>) -> Self {
        Self {
            message,
            span: Some(span),
        }
    }
}

impl From<String> for Error {
    fn from(message: String) -> Self {
        Self {
            message,
            span: None,
        }
    }
}

impl From<biblatex::ParseError> for Error {
    fn from(e: biblatex::ParseError) -> Self {
        Self::at(e.to_string(), e.span)
    }
}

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

pub(super) fn rows(path: &str, source: &str) -> Result<Vec<String>, Error> {
    let ext = path
        .rsplit_once('.')
        .map(|(_, ext)| ext.to_ascii_lowercase());
    match ext.as_deref() {
        Some("bib") => bib(source),
        Some("toml") => tables(source),
        _ => Err("expected a .bib or .toml file".to_string().into()),
    }
    .map_err(|e| Error {
        message: format!("{path}: {}", e.message),
        span: e.span.filter(|range| source.get(range.clone()).is_some()),
    })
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
    persons: &[Person],
    author_span: impl FnOnce() -> Option<Range<usize>>,
    get: impl Fn(&str) -> Result<Option<String>, Error>,
) -> Result<String, Error> {
    if key.is_empty() || key.contains(['\t', '\r', '\n']) {
        return Err(format!("invalid bibliography key {key:?}").into());
    }
    if authors.iter().any(|a| a.trim().is_empty()) {
        return Err(Error {
            message: format!("empty author for {key:?}"),
            span: author_span(),
        });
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
    // Keep the lossless display fields above, including unnormalized TOML
    // authors. A style may additionally need the source's name components,
    // protected title case, and fields specific to a kind of publication.
    details::append(&mut record, persons);
    for name in details::EXTRA {
        record.push(line(&get(name)?.unwrap_or_default()));
    }
    record.push(get("edition")?.map_or_else(String::new, |s| line(&s).to_ascii_lowercase()));
    Ok(record.join("\t"))
}

fn tables(source: &str) -> Result<Vec<String>, Error> {
    use serde::Deserialize;
    use toml::{
        Spanned, Value,
        de::{DeTable, ValueDeserializer},
    };

    let parse_error = |mut e: toml::de::Error| {
        e.set_input(Some(source));
        Error {
            message: e.to_string(),
            span: e.span(),
        }
    };
    // Keep root order and the parser's byte spans. Deserialize each entry
    // from the parsed table so numbers follow toml::Value's conversions.
    let root = DeTable::parse(source).map_err(parse_error)?;
    root.into_inner()
        .into_iter()
        .map(|(id, item)| {
            let key = id.get_ref().as_ref();
            if item.get_ref().as_table().is_none() {
                return Err(Error::at(
                    format!("expected a table for {key:?}"),
                    item.span(),
                ));
            }
            let table =
                HashMap::<String, Spanned<Value>>::deserialize(ValueDeserializer::from(item))
                    .map_err(parse_error)?;
            let invalid = |field: &str, value: &Spanned<Value>| {
                Error::at(
                    format!("invalid bibliography field [{key}].{field}"),
                    value.span(),
                )
            };
            let kind = match table.get("kind") {
                None => "misc",
                Some(v) => v.get_ref().as_str().ok_or_else(|| invalid("kind", v))?,
            };
            let mut authors = vec![];
            let names = table.get("authors");
            if let Some(v) = names {
                for name in v
                    .get_ref()
                    .as_array()
                    .ok_or_else(|| invalid("authors", v))?
                {
                    authors.push(
                        name.as_str()
                            .ok_or_else(|| invalid("authors", v))?
                            .to_owned(),
                    );
                }
            }
            let persons: Vec<_> = authors
                .iter()
                .map(|name| {
                    Person::parse(&[biblatex::Spanned::detached(biblatex::Chunk::Normal(
                        name.clone(),
                    ))])
                })
                .collect();
            row(
                key,
                kind,
                authors,
                &persons,
                || names.map(Spanned::span),
                |name| match table.get(match name {
                    "sentence-title" => "title",
                    "mid-note" => "note",
                    _ => name,
                }) {
                    None => Ok(None),
                    Some(v) => match v.get_ref() {
                        Value::String(s) if name == "mid-note" => {
                            Ok(Some(details::lower_initial(s.clone())))
                        }
                        Value::String(s) => Ok(Some(s.clone())),
                        Value::Integer(n) => Ok(Some(n.to_string())),
                        _ if details::EXTRA.contains(&name) => Ok(None),
                        _ => Err(invalid(name, v)),
                    },
                },
            )
            .map_err(|mut e| {
                e.span.get_or_insert_with(|| id.span());
                e
            })
        })
        .collect()
}

fn bib(source: &str) -> Result<Vec<String>, Error> {
    let raw = RawBibliography::parse(source)?;
    let kinds: Vec<_> = raw
        .entries
        .iter()
        .map(|item| item.v.kind.v.to_ascii_lowercase())
        .collect();
    check_expansion(&raw)?;
    let db = Bibliography::from_raw(raw)?;
    db.iter()
        .zip(kinds)
        .filter(|(_, kind)| kind != "xdata")
        .map(|(item, kind)| {
            let field = item.get("author");
            let persons = match field {
                Some(names) => names
                    .parse::<Vec<Person>>()
                    .map_err(|e| Error::at(format!("author for {:?}: {e}", item.key), e.span))?,
                None => vec![],
            };
            let authors = persons.iter().map(ToString::to_string).collect();
            let editors = if persons.is_empty() {
                item.get("editor")
                    .and_then(|cs| cs.parse::<Vec<Person>>().ok())
            } else {
                None
            };
            row(
                &item.key,
                &kind,
                authors,
                editors.as_deref().unwrap_or(&persons),
                || field.map(ChunksExt::span),
                |name| {
                    if name == "sentence-title" {
                        return Ok(item.get("title").map(|cs| details::sentence(source, cs)));
                    }
                    if name == "mid-note" {
                        return Ok(item.get("note").map(|cs| details::mid_note(source, cs)));
                    }
                    let chunks = item.get(name).or_else(|| match name {
                        "journal" => item.get("journaltitle"),
                        "number" => item.get("issue"),
                        "school" => item.get("institution"),
                        "address" => item.get("location"),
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
                    Ok(chunks.map(|cs| parts::field(source, cs)))
                },
            )
        })
        .collect()
}

// biblatex resolves both abbreviations and parent entries recursively. Check
// the actual expansion graph before calling it, including names obtained by
// concatenation. A bad editing revision must not overflow the Wasm stack.
fn check_expansion(raw: &RawBibliography<'_>) -> Result<(), Error> {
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
                return Err(Error::at(
                    format!(
                        "duplicate field {name} for {:?} at {:?}",
                        item.v.key.v, pair.key.span
                    ),
                    pair.key.span.clone(),
                ));
            }
            let mut todo = vec![(&pair.value.v, 0)];
            while let Some((chunks, depth)) = todo.pop() {
                if depth > 32 || remaining < chunks.len() {
                    return Err(Error::at(
                        format!("cyclic or excessive abbreviation for {:?}", item.v.key.v),
                        pair.value.span.clone(),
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
    let db = Bibliography::from_raw(links)?;
    for item in db.iter() {
        // Keep the incoming field on the stack. This also identifies the
        // offending edge if the bounded traversal runs out of depth.
        let mut todo = vec![(item, 0, None)];
        while let Some((entry, depth, incoming)) = todo.pop() {
            if depth > 32 || remaining == 0 {
                return Err(Error {
                    message: format!("cyclic or excessive crossref for {:?}", item.key),
                    span: incoming.map(ChunksExt::span),
                });
            }
            remaining -= 1;
            let mut names = Vec::new();
            if let Some(field) = entry.get("parent") {
                let name = field
                    .parse::<String>()
                    .map_err(|e| Error::at(e.to_string(), e.span))?;
                names.push((name, field));
            }
            if let Some(field) = entry.get("parents") {
                let aliases = field
                    .parse::<Vec<String>>()
                    .map_err(|e| Error::at(e.to_string(), e.span))?;
                names.extend(aliases.into_iter().map(|name| (name, field)));
            }
            for (name, field) in names {
                let parent = db.get(&name).ok_or_else(|| {
                    Error::at(
                        format!("missing parent {name:?} for {:?}", entry.key),
                        field.span(),
                    )
                })?;
                todo.push((parent, depth + 1, Some(field)));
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
    fn toml_preserves_integer_conversion_and_rejects_overflow() {
        let expected = rows("refs.toml", "[x]\nyear = 2026").unwrap();
        for value in ["2_026", "+2026", "0x7ea"] {
            let text = format!("[x]\nyear = {value}");
            assert_eq!(rows("refs.toml", &text).unwrap(), expected);
        }
        let text = "[x]\nyear = 9223372036854775808";
        let span = rows("refs.toml", text).unwrap_err().span.unwrap();
        assert_eq!(&text[span], "9223372036854775808");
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
    fn locations_use_byte_offsets_in_the_unmodified_source() {
        for (path, text, token) in [
            ("refs.bib", "@misc{x, title={題📚},\n journal ? {誌}}", "?"),
            ("refs.bib", "@misc{x, title={題📚},\n TITLE={別}}", "TITLE"),
            ("refs.bib", "@misc{x,\n crossref={missing}}", "missing"),
            ("refs.bib", "@misc{x,\n xdata={notfound}}", "notfound"),
            ("refs.toml", "[x]\ntitle=\"題📚\"\nyear ? 2026", "?"),
            ("refs.toml", "[x]\ntitle=\"題📚\"\nyear = []", "[]"),
            ("refs.toml", "[x]\nauthors = [\"青山\", 3]", "[\"青山\", 3]"),
            ("refs.toml", "[x]\nauthors = [\" \"]", "[\" \"]"),
        ] {
            let e = rows(path, text).unwrap_err();
            let span = e.span.clone().unwrap();
            let at = text.find(token).unwrap();
            assert_eq!(span.start, at, "{e:?}");
            if token != "?" {
                assert_eq!(text.get(span), Some(token));
            }
        }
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
            let err = rows(name, text).unwrap_err().message;
            assert!(
                err.starts_with(name) && err.contains(reason),
                "{text} {err}"
            );
        }
    }
}
