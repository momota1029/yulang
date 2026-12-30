//! Discretionary hyphens in English prose. All positions refer to the
//! original UTF-8 paragraph. Inline objects are represented by U+FFFC.
use std::{collections::BTreeMap, sync::Arc};

mod plain;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Patterns {
    #[default]
    Auto,
    Yumark,
    Tex,
    Ams,
}

impl Patterns {
    pub fn parse(name: &str) -> Result<Self, &'static str> {
        match name {
            "auto" => Ok(Self::Auto),
            "yumark" => Ok(Self::Yumark),
            "tex" => Ok(Self::Tex),
            "ams" => Ok(Self::Ams),
            _ => Err("unsupported English hyphenation patterns"),
        }
    }
}

/// American English patterns with optional per-document overrides.
/// Clones share the same immutable exception dictionary.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Hyphenation {
    patterns: Patterns,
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
            word.make_ascii_lowercase();
            if entries.insert(word, points).is_some() {
                return Err(format!("duplicate hyphenation exception {token:?}"));
            }
        }
        Ok(Self {
            patterns: Patterns::Auto,
            exceptions: (!entries.is_empty()).then(|| Arc::new(entries)),
        })
    }

    /// Override the pattern set for one language group. This does not
    /// change the line breaker, or export implicit breaks as explicit ones.
    pub fn with_patterns(mut self, name: &str) -> Result<Self, String> {
        self.patterns = Patterns::parse(name).map_err(|e| format!("{e} {name:?}"))?;
        Ok(self)
    }

    pub(super) fn for_layout(&self, tex: bool, ams: bool, document: Patterns) -> Self {
        let mut selected = self.clone();
        if self.patterns == Patterns::Auto {
            selected.patterns = match document {
                Patterns::Auto if !tex => Patterns::Yumark,
                Patterns::Auto if ams => Patterns::Ams,
                Patterns::Auto => Patterns::Tex,
                explicit => explicit,
            };
        }
        selected
    }

    /// Emit candidate byte boundaries in increasing order. The caller
    /// chooses line breaks and checks shaped glyph cluster boundaries.
    pub fn points(&self, text: &str, emit: impl FnMut(usize)) {
        self.prose_points(text, false, emit);
    }

    pub(super) fn prose_points(&self, text: &str, japanese: bool, mut emit: impl FnMut(usize)) {
        let ptex = japanese && self.patterns == Patterns::Tex;
        self.tokens(text, ptex, |offset, word, key, override_points| {
            // An author's exact exception can include a mixed-case name
            // or explicitly allow a shorter fragment than the patterns.
            let points = if override_points.is_some() {
                override_points
            } else if word.len() < LEFT + RIGHT
                || !ptex && !word.as_bytes()[1..].iter().all(u8::is_ascii_lowercase)
            {
                return;
            } else {
                match self.patterns {
                    Patterns::Ams => plain::ams_exception(key).or_else(|| standard_exception(key)),
                    _ => standard_exception(key),
                }
            };
            if let Some(points) = points {
                for &point in points {
                    emit(offset + usize::from(point));
                }
                return;
            }
            if matches!(self.patterns, Patterns::Tex | Patterns::Ams) {
                plain::points(key, |at| emit(offset + at));
                return;
            }
            let mut at = 0;
            for part in hypher::hyphenate(key, hypher::Lang::English) {
                at += part.len();
                if at < word.len() {
                    emit(offset + at);
                }
            }
        });
    }

    /// Match author exceptions for backends with their own line breaking.
    /// Offsets in a match are relative to the beginning of the word.
    pub fn overrides(&self, text: &str, mut emit: impl FnMut(std::ops::Range<usize>, &[u8])) {
        if self.exceptions.is_none() {
            return;
        }
        self.tokens(text, false, |offset, word, _, points| {
            if let Some(points) = points {
                emit(offset..offset + word.len(), points);
            }
        });
    }

    fn tokens(
        &self,
        text: &str,
        ptex: bool,
        mut emit: impl FnMut(usize, &str, &str, Option<&[u8]>),
    ) {
        // Keep a whole token intact for classification. Splitting into
        // letter runs first would hyphenate parts of URLs and identifiers.
        // Han and kana are boundaries in mixed prose even without spaces.
        // TeX does not rehyphenate the two halves of a compound joined
        // by -- or ---. Its existing discretionary is still available.
        let tex = matches!(self.patterns, Patterns::Tex | Patterns::Ams);
        let separator = |c: char| {
            c.is_whitespace()
                || (!tex && matches!(c, '—' | '–'))
                || (ptex && matches!(c, '（' | '）' | '「' | '」' | '『' | '』' | '：' | '；'))
                || matches!(c, '\u{fffc}' | '、' | '。' | '，' | '．'
                | '\u{3041}'..='\u{30ff}' | '\u{3400}'..='\u{4dbf}' | '\u{4e00}'..='\u{9fff}'
                | '\u{f900}'..='\u{faff}' | '\u{20000}'..='\u{323af}')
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
            // jsclasses sets \uchyph=1. In roman prose the first period
            // ends the letter run in a file name such as SampleFile.tex.
            // Keep paths, URLs and identifiers containing underscores
            // intact. The caller also excludes typewriter glyphs.
            let word = if ptex
                && let Some((base, extension)) = word.split_once('.')
                && !extension.is_empty()
                && extension.bytes().all(|b| b.is_ascii_alphanumeric())
            {
                base
            } else {
                word
            };
            if !(2..=MAX_WORD).contains(&word.len()) {
                continue;
            }
            // Every interior boundary of an ASCII letter run is also a
            // grapheme boundary. Reject digits, marks and punctuation even
            // when an override happens to match a substring of this token.
            if !word.bytes().all(|b| b.is_ascii_alphabetic()) {
                continue;
            }
            let mut buffer;
            let key = if word.bytes().any(|b| b.is_ascii_uppercase()) {
                buffer = [0; MAX_WORD];
                let lower = &mut buffer[..word.len()];
                lower.copy_from_slice(word.as_bytes());
                lower.make_ascii_lowercase();
                std::str::from_utf8(lower).unwrap()
            } else {
                word
            };
            let points = self
                .exceptions
                .as_ref()
                .and_then(|map| map.get(key))
                .map(Vec::as_slice);
            emit(offset, word, key, points);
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

#[cfg(test)]
mod tests {
    use super::*;
    use unicode_segmentation::UnicodeSegmentation;

    fn marked(h: &Hyphenation, input: &str) -> String {
        let mut start = 0;
        let mut output = String::new();
        h.points(input, |at| {
            assert!(at > start && at < input.len());
            assert!(input.grapheme_indices(true).any(|(i, _)| i == at));
            output.push_str(&input[start..at]);
            output.push('-');
            start = at;
        });
        output.push_str(&input[start..]);
        output
    }

    #[test]
    fn automatic_words_and_the_separate_tex_exceptions() {
        let h = Hyphenation::new("en-US", "").unwrap();
        assert_eq!(
            marked(&h, "🌊 「Extensive」, (hyphenation).\u{fffc}extensive!"),
            "🌊 「Ex-ten-sive」, (hy-phen-ation).\u{fffc}ex-ten-sive!"
        );
        let exceptions = "as-so-ciate as-so-ciates dec-li-na-tion oblig-a-tory phil-an-thropic
present presents project projects reci-procity re-cog-ni-zance ref-or-ma-tion ret-ri-bu-tion ta-ble";
        assert_eq!(marked(&h, &exceptions.replace('-', "")), exceptions);
    }

    #[test]
    fn line_algorithm_class_and_author_have_independent_hyphenation_rules() {
        let h = Hyphenation::new("en", "").unwrap();
        let input = "Gaussian geometric nonempty every";
        let tex = "Gaus-sian ge-o-met-ric nonempty ev-ery";
        let ams = "Gauss-ian geo-met-ric nonempty ev-ery";
        let yumark = "Gauss-ian geo-met-ric non-empty every";
        assert_eq!(
            marked(&h.for_layout(false, true, Patterns::Auto), input),
            yumark
        );
        assert_eq!(
            marked(&h.for_layout(true, false, Patterns::Auto), input),
            tex
        );
        assert_eq!(
            marked(&h.for_layout(true, true, Patterns::Auto), input),
            ams
        );
        for (key, expected) in [("tex", tex), ("ams", ams), ("yumark", yumark)] {
            let document = Patterns::parse(key).unwrap();
            assert_eq!(
                marked(&h.for_layout(false, true, document), input),
                expected
            );
            assert_eq!(
                marked(&h.for_layout(true, false, document), input),
                expected
            );
            let selected = h.clone().with_patterns(key).unwrap();
            assert_eq!(
                marked(&selected.for_layout(true, false, Patterns::Yumark), input),
                expected
            );
            assert_eq!(
                marked(&selected.for_layout(false, true, Patterns::Ams), input),
                expected
            );
        }
        let author = Hyphenation::new("en-US", "Gaussian non-emp-ty").unwrap();
        assert_eq!(
            marked(
                &author.for_layout(true, true, Patterns::Ams),
                "Gaussian nonempty"
            ),
            "Gaussian non-emp-ty"
        );
        assert!(h.with_patterns("missing").is_err());
    }

    #[test]
    fn tex_avoids_extra_hyphenation_in_a_ligature_compound() {
        let input = "curvature–dimension tropical—geometry";
        let h = Hyphenation::default();
        assert_eq!(
            marked(&h.for_layout(true, true, Patterns::Auto), input),
            input
        );
        assert_ne!(
            marked(&h.for_layout(false, true, Patterns::Auto), input),
            input
        );
    }

    #[test]
    fn japanese_prose_separates_english_words_without_ascii_spaces() {
        let h = Hyphenation::new("en", "").unwrap();
        assert_eq!(
            marked(&h, "関数extensiveはhyphenationの例"),
            "関数ex-ten-siveはhy-phen-ationの例"
        );
        assert_eq!(
            marked(
                &h,
                "式example_extensiveとhttps://example.org/hyphenationを参照"
            ),
            "式example_extensiveとhttps://example.org/hyphenationを参照"
        );
    }

    #[test]
    fn ptex_uses_lowercase_patterns_for_a_mixed_case_roman_file_name() {
        let input = "参照（ProfileLimitMinimality.lean）；文";
        let h = Hyphenation::default().for_layout(true, false, Patterns::Tex);
        let points = |h: &Hyphenation, text, japanese| {
            let mut cuts = Vec::new();
            h.prose_points(text, japanese, |at| cuts.push(at));
            cuts
        };
        // upLaTeX \showhyphens: Pro-file-Lim-it-Min-i-mal-ity.lean
        let start = "参照（".len();
        assert_eq!(
            points(&h, input, true),
            [3, 7, 10, 12, 15, 16, 19].map(|n| start + n)
        );
        assert!(points(&h, input, false).is_empty());
        assert!(points(&h, "参照（path/SomeExample.lean）；文", true).is_empty());
        assert!(points(&h, "Some_Example.lean https://www.example.org", true).is_empty());
        let fixed = Hyphenation::new("en", "ProfileLimitMinimality")
            .unwrap()
            .for_layout(true, false, Patterns::Tex);
        assert!(points(&fixed, input, true).is_empty());
        assert!(points(&Hyphenation::default(), input, true).is_empty());
    }

    #[test]
    fn exceptions_replace_all_other_candidates() {
        let h = Hyphenation::new("en", "Exten-sive hyphenation PRO-JECT").unwrap();
        assert_eq!(
            marked(&h.clone(), "extensive Hyphenation Project"),
            "exten-sive Hyphenation Pro-ject"
        );
        assert_ne!(h, Hyphenation::default());
        let mixed = Hyphenation::new("en-US", "Yu-mark Co-op Te-X").unwrap();
        assert_eq!(
            marked(&mixed, "YuMark COOP TeX YuMark2 https://YuMark"),
            "Yu-Mark CO-OP Te-X YuMark2 https://YuMark"
        );
        assert!(Hyphenation::new("en-GB", "").is_err());
        for bad in [
            "-",
            "-break",
            "break-",
            "br--eak",
            "a1",
            "a_b",
            "ta-ble Table",
            "café",
        ] {
            assert!(Hyphenation::new("en", bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn skip_non_prose_and_long_tokens_without_splitting_them() {
        let h = Hyphenation::default();
        let tokens = r"https://example.org/extensive?word=hyphenation example.com extensive@example.net
obj.extensive extensive::example example_extensive extensive1 example42extensive
exampleExtensive EXTENSIVE \extensive $extensive$ x=extensive 123-extensive
exténsive [name](https://example.com/extensive) #extensive";
        assert_eq!(marked(&h, tokens), tokens);
        assert_eq!(marked(&h, "extensive\u{301}"), "extensive\u{301}");
        let long = "extensive".repeat(500);
        assert_eq!(marked(&h, &long), long);
        assert!(Hyphenation::new("en", &long).is_err());
        // This token exceeds hypher's inline storage.
        let normal = "pneumonoultramicroscopicsilicovolcanoconiosis";
        assert_eq!(marked(&h, normal).replace('-', ""), normal);
    }
}
