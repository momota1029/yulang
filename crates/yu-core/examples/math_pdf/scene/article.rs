//! Typographic roles from the English article class. A missing Roman family
//! selects the ordinary body pair. Uncovered characters fall back per run.
use super::super::texts;
use rustybuzz::ttf_parser::Face;
use yu_core::typeset::pdf::mixed::{
    Alignment, Paragraph,
    book::{Book, Folio, Head},
};

const PT: f32 = 72. / 72.27;

/// For plain Japanese documents, prefer the configured body pair.
/// Fall back for an entire Latin word only if a glyph is missing.
/// Keep byte offsets intact for hit testing and editor selections.
pub(super) struct Fallback<'a>([(Face<'a>, Face<'a>); 2]);

impl<'a> Fallback<'a> {
    pub fn new(bodies: &'a [impl AsRef<[u8]>]) -> Option<Self> {
        if !texts::has_roman(bodies) {
            return None;
        }
        let parse = |i: usize| Face::parse(bodies[i].as_ref(), 0).ok();
        Some(Self([(parse(0)?, parse(2)?), (parse(1)?, parse(3)?)]))
    }

    pub fn text(&self, p: &mut Paragraph, text: &str, face: usize, size: Option<f32>) {
        if face > 1 || !texts::extra_latin(text) {
            p.styled_text(text, face, size);
            return;
        }
        use unicode_script::{Script, UnicodeScript};
        let (chosen, roman) = &self.0[face];
        let mut emitted = 0;
        let mut word = 0;
        for (at, c) in text.char_indices().chain([(text.len(), '\0')]) {
            if c.is_alphabetic()
                && c.script() == Script::Latin
                && !matches!(c, 'Ａ'..='Ｚ'|'ａ'..='ｚ')
            {
                continue;
            }
            let name = &text[word..at];
            if !name.is_ascii()
                && name.chars().any(|ch| chosen.glyph_index(ch).is_none())
                && name.chars().all(|ch| roman.glyph_index(ch).is_some())
            {
                if emitted < word {
                    p.styled_text(&text[emitted..word], face, size);
                }
                p.styled_text(name, face + 2, size);
                emitted = at;
            }
            word = at + c.len_utf8();
        }
        if emitted < text.len() {
            p.styled_text(&text[emitted..], face, size);
        }
    }
}

pub(super) struct Article<'a> {
    fonts: Vec<Face<'a>>,
    title: Option<usize>,
    authors: Vec<usize>,
    role: &'a str,
    next: &'a str,
}

impl<'a> Article<'a> {
    pub fn new(bodies: &'a [impl AsRef<[u8]>]) -> Self {
        let fonts = if texts::has_roman(bodies) {
            bodies[2..]
                .iter()
                .filter_map(|b| Face::parse(b.as_ref(), 0).ok())
                .collect()
        } else {
            Vec::new()
        };
        Self {
            fonts,
            title: None,
            authors: vec![],
            role: "",
            next: "",
        }
    }

    pub fn part(&mut self, name: &'a str) {
        self.next = name;
    }

    pub fn start(&mut self, index: usize, p: &mut Paragraph) {
        self.role = std::mem::take(&mut self.next);
        p.line_pitch = std::num::NonZeroU32::new(match self.role {
            "title" => 13_948,                // 14 TeX pt
            "abstract" | "keywords" => 9_963, // 10 TeX pt
            _ => 0,
        });
        match self.role {
            "title" => {
                if index == 0 {
                    p.top_space = 31_900;
                }
                self.title = Some(index);
            }
            "author" => self.authors.push(index),
            "abstract" => {
                p.side_inset = 36;
                p.block.align = Alignment::Justify;
                p.styled_text(
                    "Abstract.  ",
                    if self.fonts.is_empty() { 0 } else { 5 },
                    Some(8. * PT),
                );
            }
            "keywords" => p.side_inset = 36,
            "section" | "subsection" => p.keep_whole = true,
            _ => return,
        }
        p.keep_next = true;
    }

    pub fn finish(self, book: Option<&mut Book>, paragraphs: &[Paragraph]) {
        let Some(book) = book else { return };
        if !matches!(book.position, Folio::Running(_)) {
            return;
        }
        if !self.fonts.is_empty() {
            book.position = Folio::Running(6);
        }
        let head = |i: usize| paragraphs[i].plain_text().replace(['\n', '\u{fffc}'], " ");
        if let Some(i) = self.title {
            book.recto = Head::Fixed(head(i));
        }
        if !self.authors.is_empty() {
            book.verso = Head::Fixed(
                self.authors
                    .into_iter()
                    .map(head)
                    .collect::<Vec<_>>()
                    .join(", "),
            );
        }
    }

    pub fn text(
        &self,
        p: &mut Paragraph,
        text: &str,
        face: usize,
        size: Option<f32>,
        target: Option<usize>,
    ) {
        let caps;
        let text = if matches!(self.role, "title" | "author") {
            // Keep the byte length and every source boundary for the editor.
            caps = text.to_ascii_uppercase();
            &caps[..]
        } else {
            text
        };
        let size = size.map(|n| n * PT);
        let mut emit = |s: &str, id| {
            if s.is_empty() {
                return;
            }
            if let Some(dest) = target {
                p.reference(s, id, size, dest)
            } else {
                p.styled_text(s, id, size)
            }
        };
        if self.fonts.is_empty() || face > 1 {
            return emit(text, face);
        }
        let mut roman = match self.role {
            "section" => 5,
            "subsection" => 3,
            _ if face == 1 => 3,
            _ if size.is_some_and(|n| n <= 8.) => 4,
            _ => 2,
        };
        let mut body = text;
        if self.role == "section"
            && let Some((n, _)) = text.split_once(". ")
        {
            emit(&text[..n.len() + 2], 2);
            body = &text[n.len() + 2..];
        }
        let font = &self.fonts[roman - 2];
        let mut start = 0;
        let preferred = roman;
        for (index, ch) in body.char_indices() {
            let next = if ch == '\n' || font.glyph_index(ch).is_some() {
                preferred
            } else {
                face
            };
            if next != roman {
                emit(&body[start..index], roman);
                roman = next;
                start = index;
            }
        }
        emit(&body[start..], roman);
    }
}
