//! Syntax in one attached file, independent of catalogue evaluation.
//! A declared key is a search hit, never proof that a formatter used it.
use serde::Serialize;
use std::ops::Range;

#[derive(Default, Serialize)]
pub(crate) struct Attachment {
    keys: Vec<(String, Range<usize>, usize)>,
    tokens: Vec<(usize, usize, &'static str)>,
}

pub(crate) fn scan(name: &str, source: &str) -> Option<Attachment> {
    use yu_core::effect::nominal::syntax::script::editor::attachment::{self, Mark};
    let marks = attachment::scan(std::path::Path::new(name), source)?.ok()?;
    // Count lines and textarea units in one forward pass.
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
