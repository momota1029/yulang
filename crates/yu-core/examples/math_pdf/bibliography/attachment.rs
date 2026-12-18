//! Syntax in one attached file, independent of catalogue evaluation.
//! A declared key is a search hit, never proof that a formatter used it.
use serde::Serialize;
use std::ops::Range;

#[derive(Default, Serialize)]
pub(crate) struct Attachment {
    keys: Vec<(String, Range<usize>, usize)>,
    tokens: Vec<(usize, usize, &'static str)>,
}

struct Mark {
    span: Range<usize>,
    kind: &'static str,
    key: Option<String>,
}

impl Mark {
    fn token(span: Range<usize>, kind: &'static str) -> Self {
        Self {
            span,
            kind,
            key: None,
        }
    }

    fn key(span: Range<usize>, key: &str) -> Self {
        Self {
            span,
            kind: "label",
            key: Some(key.to_owned()),
        }
    }
}

pub(crate) fn scan(name: &str, source: &str) -> Option<Attachment> {
    let mut marks = Vec::new();
    match name.rsplit_once('.')?.1.to_ascii_lowercase().as_str() {
        "bib" => {
            let raw = biblatex::RawBibliography::parse(source).ok()?;
            for abbreviation in raw.abbreviations {
                marks.push(Mark::token(abbreviation.key.span, "property"));
            }
            for item in raw.entries {
                let entry = item.v;
                marks.push(Mark::token(entry.kind.span, "keyword"));
                if !entry.kind.v.eq_ignore_ascii_case("xdata") {
                    marks.push(Mark::key(entry.key.span, entry.key.v));
                }
                for field in entry.fields {
                    marks.push(Mark::token(field.key.span, "property"));
                }
            }
        }
        "toml" => {
            let root = toml::de::DeTable::parse(source).ok()?;
            for (id, value) in root.into_inner() {
                let Some(table) = value.get_ref().as_table() else {
                    continue;
                };
                marks.push(Mark::key(id.span(), id.get_ref().as_ref()));
                for (key, _) in table {
                    marks.push(Mark::token(key.span(), "property"));
                }
            }
        }
        _ => return None,
    }

    // Table iteration and separate BibTeX abbreviation lists need not be
    // source-ordered. Count lines and UTF-16 units in one forward pass.
    marks.sort_unstable_by_key(|m| m.span.start);
    let mut result = Attachment::default();
    let (mut byte, mut unit, mut line) = (0, 0, 1);
    for Mark { span, kind, key } in marks {
        let gap = source.get(byte..span.start)?;
        let token = source.get(span.clone())?;
        line += gap.bytes().filter(|&b| b == b'\n').count();
        let from = unit + gap.encode_utf16().count();
        unit = from + token.encode_utf16().count();
        byte = span.end;
        result.tokens.push((from, unit, kind));
        if let Some(key) = key {
            result.keys.push((key, span, line));
        }
        line += token.bytes().filter(|&b| b == b'\n').count();
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bib_keys_are_entries_in_source_order_not_fields_or_abbreviations() {
        let source = "% 論📚\n@misc{left, title={right}}\n@string{right=\"題\"}\n@xdata{meta, year=2025}\n@book{right, title=right}";
        let view = scan("論文.BIB", source).unwrap();
        let sites: Vec<_> = view
            .keys
            .iter()
            .map(|(key, range, line)| (key.as_str(), &source[range.clone()], *line))
            .collect();
        assert_eq!(sites, [("left", "left", 2), ("right", "right", 5)]);
        let utf16 = source.encode_utf16().collect::<Vec<_>>();
        let fields: Vec<_> = view
            .tokens
            .into_iter()
            .filter(|t| t.2 == "property")
            .map(|(a, b, _)| String::from_utf16(&utf16[a..b]).unwrap())
            .collect();
        assert_eq!(fields, ["title", "right", "year", "title"]);
    }

    #[test]
    fn toml_uses_decoded_keys_and_selects_the_original_quoted_token() {
        let source = "# 📚\n[\"a\\u002Eb\"]\ntitle = 'a'\n[other]\nyear = 2026";
        let view = scan("refs.toml", source).unwrap();
        let (key, range, line) = &view.keys[0];
        assert_eq!(
            (key.as_str(), &source[range.clone()], *line),
            ("a.b", r#""a\u002Eb""#, 2)
        );
        assert_eq!(view.keys[1].2, 4);
        assert!(scan("broken.toml", "[ab").is_none());
        assert!(scan("broken.bib", "@misc{ab, title ? {題}}").is_none());
        assert!(scan("custom.txt", source).is_none());
    }
}
