//! Discretionary hyphens in English prose. All positions refer to the
//! original UTF-8 paragraph. Inline objects are represented by U+FFFC.
use std::{collections::BTreeMap, sync::Arc};

/// American English patterns with optional per-document overrides.
/// Clones share the same immutable exception dictionary.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Hyphenation {
    exceptions: Option<Arc<BTreeMap<String, Vec<u8>>>>,
}

// Bound temporary storage and skip long unbroken identifiers.
const MAX_WORD: usize = 128;
const LEFT: usize = 2;
const RIGHT: usize = 3;

impl Hyphenation {
    /// Select en or en-US. Separate exceptions by whitespace. A bare word
    /// forbids hyphenation and hyphens specify the only allowed breaks.
    pub fn new(language: &str, exceptions: &str) -> Result<Self, String> {
        if !language.eq_ignore_ascii_case("en") && !language.eq_ignore_ascii_case("en-US") {
            return Err(format!("unsupported hyphenation language {language:?}"));
        }
        let mut entries = BTreeMap::new();
        for token in exceptions.split_whitespace() {
            let mut word = String::new();
            let mut points = Vec::new();
            for part in token.split('-') {
                if part.is_empty()
                    || part.len() > MAX_WORD - word.len()
                    || !part.bytes().all(|b| b.is_ascii_alphabetic())
                {
                    return Err(
                        "expected an English hyphenation exception such as hy-phen-ation".into(),
                    );
                }
                if !word.is_empty() {
                    points.push(word.len() as u8);
                }
                word.push_str(part);
            }
            if points
                .iter()
                .any(|&i| usize::from(i) < LEFT || usize::from(i) + RIGHT > word.len())
            {
                return Err(format!(
                    "hyphenation exception {token:?} must leave two letters before and three after each break"
                ));
            }
            word.make_ascii_lowercase();
            if entries.insert(word, points).is_some() {
                return Err(format!("duplicate hyphenation exception {token:?}"));
            }
        }
        Ok(Self {
            exceptions: (!entries.is_empty()).then(|| Arc::new(entries)),
        })
    }

    /// Emit candidate byte boundaries in increasing order. The caller
    /// chooses line breaks and checks shaped glyph cluster boundaries.
    pub fn points(&self, text: &str, mut emit: impl FnMut(usize)) {
        // Keep a whole token intact for classification. Splitting into
        // letter runs first would hyphenate parts of URLs and identifiers.
        let separator = |c: char| {
            c.is_whitespace() || matches!(c, '\u{fffc}' | '、' | '。' | '，' | '．' | '—' | '–')
        };
        let mut start = 0;
        for (end, sep) in text.match_indices(separator).chain([(text.len(), "")]) {
            let token = text[start..end]
                .trim_start_matches(['(', '[', '"', '\'', '‘', '“', '「', '『', '（']);
            start = end + sep.len();
            let offset = end - token.len();
            let word = token.trim_end_matches([
                ')', ']', '"', '\'', '’', '”', '」', '』', '）', '.', ',', ':', ';', '?', '!',
            ]);
            if !(LEFT + RIGHT..=MAX_WORD).contains(&word.len()) {
                continue;
            }
            // Every interior boundary of an ASCII letter run is also a
            // grapheme boundary. Avoid mixed-case names, acronyms and
            // words containing digits, combining marks or punctuation.
            let bytes = word.as_bytes();
            if !bytes[0].is_ascii_alphabetic() || !bytes[1..].iter().all(u8::is_ascii_lowercase) {
                continue;
            }
            let mut buffer = [0; MAX_WORD];
            let key = if bytes[0].is_ascii_uppercase() {
                let lower = &mut buffer[..bytes.len()];
                lower.copy_from_slice(bytes);
                lower[0].make_ascii_lowercase();
                std::str::from_utf8(lower).unwrap()
            } else {
                word
            };
            if let Some(points) = self
                .exceptions
                .as_ref()
                .and_then(|entries| entries.get(key))
                .map(Vec::as_slice)
                .or_else(|| standard_exception(key))
            {
                for &point in points {
                    emit(offset + usize::from(point));
                }
                continue;
            }
            let mut at = 0;
            for part in hypher::hyphenate(key, hypher::Lang::English) {
                at += part.len();
                if at < word.len() {
                    emit(offset + at);
                }
            }
        }
    }
}

// hyph-utf8 hyph-en-us.tex (2005-05-30), also the pattern set encoded
// by hypher's English trie. The separate TeX exceptions take priority.
// Copyright (C) 1990, 2004, 2005 Gerard D.C. Kuiken
// Copying and distribution of this file, with or without modification,
// are permitted in any medium without royalty provided the copyright
// notice and this notice are preserved.
fn standard_exception(word: &str) -> Option<&'static [u8]> {
    Some(match word {
        "associate" | "associates" => &[2, 4],
        "declination" | "reformation" | "retribution" => &[3, 5, 7],
        "obligatory" => &[5, 6],
        "philanthropic" => &[4, 6],
        "present" | "presents" | "project" | "projects" => &[],
        "reciprocity" => &[4],
        "recognizance" => &[2, 5, 7],
        "table" => &[2],
        _ => return None,
    })
}

// hypher 0.1.5, Laurenz (https://github.com/typst/hypher)
// MIT License
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
// SOFTWARE.
