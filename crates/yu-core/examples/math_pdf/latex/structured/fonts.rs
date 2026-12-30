//! Keep the optical sizes of Computer Modern under pdfLaTeX and (u)pLaTeX.
use super::Ams;
use std::{collections::BTreeSet, fmt::Write};

impl Ams {
    pub(in super::super) fn pdftex_fonts(
        &self,
        text: impl Iterator<Item = char>,
        typewriter_underscore: bool,
    ) -> String {
        TextFonts {
            lmodern: self.lmodern,
            amsart: true,
        }
        .preamble(text, typewriter_underscore)
    }
}

pub(in super::super) struct TextFonts {
    pub lmodern: bool,
    pub amsart: bool,
}

impl TextFonts {
    pub(in super::super) fn preamble(
        self,
        text: impl Iterator<Item = char>,
        typewriter_underscore: bool,
    ) -> String {
        if self.lmodern {
            // The native Latin Modern bank uses EC (T1) metrics.
            return "\\usepackage[T1]{fontenc}\n\\usepackage{lmodern}".into();
        }
        // LaTeX already composes ordinary accents in OT1, and
        // amsart supplies its own eth and d-stroke. Use NFSS fallbacks
        // only for missing symbols. Register both cases for running
        // heads and titles that amsart uppercases after export.
        let mut symbols = BTreeSet::new();
        if typewriter_underscore {
            symbols.insert("textunderscore");
        }
        let mut ogonek = false;
        for c in text {
            match c {
                'Ą' | 'ą' | 'Ę' | 'ę' | 'Į' | 'į' | 'Ų' | 'ų' | 'Ǫ' | 'ǫ' | '˛' => {
                    ogonek = true
                }
                'Þ' | 'þ' => symbols.extend(["TH", "th"]),
                'Ð' | 'ð' if !self.amsart => symbols.extend(["DH", "dh"]),
                'Đ' | 'đ' if !self.amsart => symbols.extend(["DJ", "dj"]),
                'Ŋ' | 'ŋ' => symbols.extend(["NG", "ng"]),
                '«' => symbols.extend(["guillemetleft"]),
                '»' => symbols.extend(["guillemetright"]),
                '‹' => symbols.extend(["guilsinglleft"]),
                '›' => symbols.extend(["guilsinglright"]),
                '‚' => symbols.extend(["quotesinglbase"]),
                '„' => symbols.extend(["quotedblbase"]),
                _ => {}
            }
        }
        if !ogonek && symbols.is_empty() {
            return String::new();
        }
        // fontenc selects the last encoding for all other text.
        let mut out = String::from(r"\usepackage[T1,OT1]{fontenc}");
        if ogonek {
            out.push_str("\n\\DeclareTextAccentDefault{\\k}{T1}");
        }
        for name in symbols {
            write!(out, "\n\\DeclareTextSymbolDefault{{\\{name}}}{{T1}}").unwrap();
        }
        out
    }
}
