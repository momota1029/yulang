//! FieldBoundary. Byte search is sufficient only for whole grapheme
//! clusters. In ASCII the only joined pair is CR LF.
use super::{List, Op, Value, matches_at_boundaries};
use std::sync::Arc;
use unicode_segmentation::UnicodeSegmentation;

pub(crate) fn length(text: &str) -> usize {
    if !text.is_ascii() {
        return text.graphemes(true).count();
    }
    // A CR cannot also be the LF of the previous pair.
    let joined = text
        .match_indices('\r')
        .filter(|(i, _)| text.as_bytes().get(i + 1) == Some(&b'\n'))
        .count();
    text.len() - joined
}

// Check only the neighbors. This keeps partitioning near the beginning
// and trimming near the ends independent of the untouched text length.
pub(crate) fn plain_edge(text: &str, i: usize) -> bool {
    if i == 0 || i == text.len() {
        return true;
    }
    let bytes = text.as_bytes();
    let (left, right) = (bytes[i - 1], bytes[i]);
    left.is_ascii() && right.is_ascii() && (left, right) != (b'\r', b'\n')
}

// Unlike split, partition accepts the empty separator at offset zero.
pub(crate) fn partition<'a>(text: &'a str, sep: &str) -> Option<(&'a str, &'a str)> {
    let at = first(text, sep)?;
    Some((&text[..at], &text[at + sep.len()..]))
}

fn first(text: &str, sep: &str) -> Option<usize> {
    let at = match sep.as_bytes() {
        [] => return Some(0),
        [byte] => text.find(char::from(*byte))?,
        _ => text.find(sep)?,
    };
    if plain_edge(text, at) && plain_edge(text, at + sep.len()) {
        return Some(at);
    }
    // A rejected byte hit can overlap the first accepted separator.
    matches_at_boundaries(text, sep).next()
}

pub(super) fn split(text: &Arc<str>, sep: &str) -> List {
    match parts(text, sep) {
        Some(parts) => List::leaf(parts),
        None => List::one(Value::Text(text.clone())),
    }
}

// None denotes the original, undivided string, including an empty separator.
pub(crate) fn parts(text: &str, sep: &str) -> Option<Vec<Value>> {
    let mut fields = Vec::new();
    split_with(text, sep, |s| fields.push(Value::Text(s.into()))).then_some(fields)
}

#[cfg(feature = "syntax")]
pub(crate) fn cells(text: &str, sep: &str) -> Vec<Value> {
    let mut fields = Vec::new();
    each_cell(text, sep, |s| fields.push(Value::Text(s.into())));
    fields
}

// The unquoted reader skips a blank line only without a separator.
// The single-row and rectangular readers share both boundary rules.
#[cfg(feature = "syntax")]
pub(super) fn each_cell<'a>(text: &'a str, sep: &str, mut emit: impl FnMut(&'a str)) {
    if !split_with(text, sep, |s| emit(trim(s, Op::Trim))) {
        let value = trim(text, Op::Trim);
        if !value.is_empty() || sep.is_empty() {
            emit(value);
        }
    }
}

// Emit all fields if at least one complete separator is found.
pub(crate) fn split_with<'a>(text: &'a str, sep: &str, mut emit: impl FnMut(&'a str)) -> bool {
    if sep.is_empty() {
        return false;
    }
    if let [byte] = sep.as_bytes() {
        // For short ASCII records, repeated single-byte searches spend
        // more time setting up the search than scanning the field.
        // A CR or LF can be part of the same cluster as its neighbor.
        if text.len() <= 128 && !matches!(*byte, b'\r' | b'\n') && text.is_ascii() {
            let mut start = 0;
            for (at, &ch) in text.as_bytes().iter().enumerate() {
                if ch == *byte {
                    emit(&text[start..at]);
                    start = at + 1;
                }
            }
            if start == 0 {
                return false;
            }
            emit(&text[start..]);
            return true;
        }
        let delimiter = char::from(*byte);
        if !text.contains(delimiter) {
            return false;
        }
        if (*byte == b'\n' && !text.contains('\r'))
            || (text.is_ascii() && (!matches!(byte, b'\r' | b'\n') || !text.contains("\r\n")))
        {
            text.split(delimiter).for_each(emit);
            return true;
        }
    } else {
        if !text.contains(sep) {
            return false;
        }
        if text.is_ascii() && !text.contains('\r') {
            text.split(sep).for_each(emit);
            return true;
        }
    }
    let mut start = 0;
    for at in matches_at_boundaries(text, sep) {
        if at >= start {
            emit(&text[start..at]);
            start = at + sep.len();
        }
    }
    if start == 0 {
        // A byte match inside a grapheme was not a separator.
        return false;
    }
    emit(&text[start..]);
    true
}

pub(crate) fn trim(text: &str, op: Op) -> &str {
    let mut result = text;
    if op != Op::TrimEnd {
        let start = result.trim_start();
        result = if plain_edge(result, result.len() - start.len()) {
            start
        } else {
            result
                .grapheme_indices(true)
                .find(|(_, g)| !g.trim().is_empty())
                .map_or("", |(i, _)| &result[i..])
        };
    }
    if op != Op::TrimStart {
        let end = result.trim_end();
        result = if plain_edge(result, end.len()) {
            end
        } else {
            result
                .grapheme_indices(true)
                .rev()
                .find(|(_, g)| !g.trim().is_empty())
                .map_or("", |(i, g)| &result[..i + g.len()])
        };
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    // Use the original whole-cluster iterator for each observation,
    // including the nonoverlapping choice made by split.
    fn compare(s: &str, seps: &[&str]) {
        let text: Arc<str> = s.into();
        let clusters: Vec<_> = s.graphemes(true).collect();
        assert_eq!(length(s), clusters.len(), "{s:?}");
        let start = clusters.iter().take_while(|g| g.trim().is_empty()).count();
        let end = clusters
            .iter()
            .rev()
            .take_while(|g| g.trim().is_empty())
            .count();
        assert_eq!(trim(s, Op::TrimStart), clusters[start..].concat(), "{s:?}");
        assert_eq!(
            trim(s, Op::TrimEnd),
            clusters[..clusters.len() - end].concat(),
            "{s:?}"
        );
        assert_eq!(
            trim(s, Op::Trim),
            clusters[start..(clusters.len() - end).max(start)].concat(),
            "{s:?}"
        );
        for &sep in seps {
            let mut expected = Vec::new();
            let mut start = 0;
            let mut at = Some(0);
            if !sep.is_empty() {
                let matches = matches_at_boundaries(s, sep);
                let mut matches = matches.peekable();
                at = matches.peek().copied();
                for i in matches {
                    if i >= start {
                        expected.push(Value::Text(s[start..i].into()));
                        start = i + sep.len();
                    }
                }
            }
            expected.push(Value::Text(s[start..].into()));
            assert_eq!(first(s, sep), at, "{s:?} {sep:?}");
            assert_eq!(
                partition(s, sep),
                at.map(|i| (&s[..i], &s[i + sep.len()..])),
                "{s:?} {sep:?}"
            );
            assert_eq!(split(&text, sep).slice(), expected, "{s:?} {sep:?}");
            #[cfg(feature = "syntax")]
            {
                if at.is_none() && trim(s, Op::Trim).is_empty() {
                    expected.clear();
                }
                for item in &mut expected {
                    let Value::Text(part) = item else {
                        unreachable!()
                    };
                    *part = trim(part, Op::Trim).into();
                }
                assert_eq!(cells(s, sep), expected, "{s:?} {sep:?}");
            }
        }
    }

    #[test]
    fn direct_byte_cuts_agree_with_graphemes() {
        let pieces = [
            "", "1", ",", ".", " ", "\t", "\u{b}", "\r", "\n", "界", "\u{301}", "\u{600}",
            "\u{3000}",
        ];
        let seps = ["", ",", ".", "\r", "\n", "\r\n", ",,", "界", "\u{301}", " "];
        for a in pieces {
            for b in pieces {
                for c in pieces {
                    compare(&format!("{a}{b}{c}"), &seps);
                }
            }
        }
    }

    #[test]
    fn rejected_hit_does_not_hide_an_overlapping_match() {
        // The first two LFs overlap the valid two-LF separator.
        compare("\r\n\n\n", &["\n\n", "\r", "\n"]);
        compare(
            "a\u{301}a,,\u{301},👩‍🔬 ",
            &["a", ",", ",,", "👩", "🔬", "👩‍🔬"],
        );
        compare(
            &format!("{}1,2,3,4.5,0\r\n", " ".repeat(65_535)),
            &[",", ".", "\n"],
        );
    }
}
