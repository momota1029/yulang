//! Typographic roles from the English article class. A missing Roman family
//! selects the ordinary body pair. Uncovered characters fall back per run.
use super::super::texts;
use rustybuzz::ttf_parser::Face;
use yu_core::typeset::pdf::mixed::{
    Alignment, ArticleSkip, Flex, Glue, Paragraph,
    book::{Book, Folio, Head},
};

const PT: f32 = 72. / 72.27;

/// For plain Japanese documents, prefer the configured body pair.
/// Fall back for an entire Latin word only if a glyph is missing.
/// Keep byte offsets intact for hit testing and editor selections.
pub(super) struct Fallback<'a>([(Face<'a>, Face<'a>); 2]);

/// A literal math symbol, accent or script in prose may be absent from
/// the face selected by the article or slide class. Use the bundled faces
/// in their stable order. If none covers it, keep the diagnostic intact.
pub(super) fn complete_runs(bodies: &[impl AsRef<[u8]>], paragraphs: &mut [Paragraph]) {
    let faces: Vec<_> = bodies
        .iter()
        .map(|b| Face::parse(b.as_ref(), 0).ok())
        .collect();
    for paragraph in paragraphs {
        paragraph.fallback_faces(|id, cluster| {
            let supports = |f: &Face<'_>| cluster.chars().all(|c| f.glyph_index(c).is_some());
            if faces.get(id).and_then(Option::as_ref).is_none_or(supports) {
                return id;
            }
            faces
                .iter()
                .position(|f| f.as_ref().is_some_and(supports))
                .unwrap_or(id)
        });
    }
}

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
    italic: Option<usize>,
    left_tags: bool,
    title: Option<usize>,
    short_title: Option<&'a str>,
    short_author: Option<&'a str>,
    authors: Vec<usize>,
    notes: usize,
    role: &'a str,
    next: &'a str,
}

impl<'a> Article<'a> {
    pub fn new(bodies: &'a [impl AsRef<[u8]>]) -> Self {
        let fonts = if bodies.get(..7).is_some_and(texts::has_roman) {
            bodies[2..]
                .iter()
                .filter_map(|b| Face::parse(b.as_ref(), 0).ok())
                .collect()
        } else {
            Vec::new()
        };
        // Slot two denotes italics in the markup. The bundled Roman
        // family itself starts at two, followed by optional families.
        let italic = bodies
            .get(7..)
            .and_then(texts::extended_fonts)
            .and_then(|f| f.italic);
        Self {
            fonts,
            italic,
            left_tags: false,
            title: None,
            short_title: None,
            short_author: None,
            authors: vec![],
            notes: 0,
            role: "",
            next: "",
        }
    }

    pub fn part(&mut self, name: &'a str) {
        if let Some(short) = name.strip_prefix("short-title ") {
            self.short_title = Some(short);
        } else if let Some(short) = name.strip_prefix("short-author ") {
            self.short_author = Some(short);
        } else if name == "left-tags" {
            self.left_tags = true;
        } else if name == "body" {
            self.role = "";
        } else {
            self.next = name;
        }
    }

    pub fn start(&mut self, index: usize, p: &mut Paragraph) {
        self.role = std::mem::take(&mut self.next);
        p.article_metrics(self.italic, self.role == "title");
        p.article_skip = match self.role {
            "section" => ArticleSkip::Section,
            "subsection" | "subsubsection" => ArticleSkip::Minor,
            "theorem" => ArticleSkip::Theorem,
            "proof" => ArticleSkip::Proof,
            _ => ArticleSkip::Fixed,
        };
        p.line_pitch = std::num::NonZeroU32::new(match self.role {
            "title" => 13_948, // 14 TeX pt
            "abstract" | "keywords" | "thanks" | "date" | "address" | "email" => 9_963,
            role if role.starts_with("subject ") => 9_963,
            _ => 0,
        });
        match self.role {
            "title" => {
                if index == 0 {
                    // AMS raises the first topskip from 10 to 42 TeX
                    // points. Its letter frame already includes the normal
                    // first baseline (0.7 of the line interval).
                    p.first_ascent = (1000. * PT * (32. + 0.7 * 12.)) as u32;
                }
                self.title = Some(index);
            }
            "author" => self.authors.push(index),
            "abstract" => {
                p.side_inset = 36;
                p.block.align = Alignment::Justify;
                p.styled_text(
                    "Abstract.",
                    if self.fonts.is_empty() { 0 } else { 5 },
                    Some(8. * PT),
                );
                // The label is set by the abstract list, with a 5pt separator.
                fixed_space(p, 625, Some(8. * PT));
            }
            "date" | "keywords" | "thanks" | "address" | "email" => {
                self.credit(index, p);
                return;
            }
            role if role.starts_with("subject ") => {
                self.credit(index, p);
                return;
            }
            "subsection" | "subsubsection" => return,
            "section" => p.keep_whole = true,
            _ => return,
        }
        p.keep_next = true;
    }

    fn credit(&mut self, index: usize, p: &mut Paragraph) {
        p.block.align = Alignment::Justify;
        p.block.indent = 12;
        if !matches!(self.role, "address" | "email") && index > 0 {
            p.bottom_at = Some((self.title.unwrap_or(0), 0));
            p.block.before = 0;
            p.article_note(self.notes == 0);
            self.notes += 1;
        }
        let upright = if self.fonts.is_empty() { 0 } else { 4 };
        let italic = self.italic.map_or(upright, |first| first + 1);
        let size = Some(8. * PT);
        match self.role {
            "date" => p.styled_text("Date: ", italic, size),
            "email" => p.styled_text("Email address: ", italic, size),
            "keywords" => {
                p.styled_text("Key words and phrases.", italic, size);
                fixed_space(p, 500, size);
            }
            role if role.starts_with("subject ") => {
                p.styled_text(&role[8..], upright, size);
                p.styled_text(" Mathematics Subject Classification.", italic, size);
                fixed_space(p, 500, size);
            }
            _ => {}
        }
    }

    pub fn finish(self, book: Option<&mut Book>, paragraphs: &mut [Paragraph]) {
        let Some(book) = book else { return };
        let roman = (!self.fonts.is_empty()).then_some((2, book.settings.size * PT));
        for p in paragraphs.iter_mut().filter(|p| p.end_label.is_some()) {
            p.article_tag(self.left_tags, roman);
        }
        if !matches!(book.position, Folio::Running(_)) {
            return;
        }
        if !self.fonts.is_empty() {
            book.position = Folio::Running(6);
        }
        let head = |i: usize| paragraphs[i].plain_text().replace(['\n', '\u{fffc}'], " ");
        if let Some(short) = self.short_title {
            book.recto = Head::Fixed(short.to_uppercase());
        } else if let Some(i) = self.title {
            book.recto = Head::Fixed(head(i));
        }
        if let Some(short) = self.short_author {
            book.verso = Head::Fixed(short.to_uppercase());
        } else if !self.authors.is_empty() {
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
            caps = capitals(text);
            &caps[..]
        } else {
            text
        };
        let size = size.map(|n| n * PT);
        let emit = |p: &mut Paragraph, s: &str, id| {
            if s.is_empty() {
                return;
            }
            if let Some(dest) = target {
                p.reference(s, id, size, dest)
            } else {
                p.styled_text(s, id, size)
            }
        };
        if face == 10 && self.fonts.len() < 9 {
            return emit(p, text, 0);
        }
        if self.fonts.is_empty() || (face > 2 && face != 10) {
            return emit(p, text, if face == 2 { 0 } else { face });
        }
        let fallback = if matches!(face, 2 | 10) { 0 } else { face };
        let mut roman = match self.role {
            _ if face == 10 => 10,
            _ if face == 2 || self.role == "subsubsection" => {
                let pt = size.unwrap_or(10.).round() as i32;
                self.italic.map_or(2, |start| {
                    start
                        + match pt {
                            ..=7 => 0,
                            8 => 1,
                            9 => 2,
                            10 => 3,
                            _ => 4,
                        }
                })
            }
            "section" | "address" => 5,
            "subsection" => 3,
            _ if face == 1 => 3,
            _ if size.is_some_and(|n| n <= 7.) => 6,
            _ if size.is_some_and(|n| n <= 8.) => 4,
            _ => 2,
        };
        let mut body = text;
        if p.byte_len() == 0
            && target.is_none()
            && matches!(self.role, "section" | "subsection" | "subsubsection")
            && let Some((n, _)) = text.split_once(". ")
            && n.bytes()
                .all(|b| b.is_ascii_digit() || b == b'.' || b.is_ascii_uppercase())
        {
            // AMS separates the upright counter and the heading by an
            // unbreakable en space, regardless of the heading typeface.
            emit(p, &text[..n.len() + 1], 2);
            fixed_space(p, 500, size);
            body = &text[n.len() + 2..];
        }
        let font = &self.fonts[roman - 2];
        let mut start = 0;
        let preferred = roman;
        for (index, ch) in body.char_indices() {
            let next = if ch == '\n' || font.glyph_index(ch).is_some() {
                preferred
            } else {
                fallback
            };
            if next != roman {
                emit(p, &body[start..index], roman);
                roman = next;
                start = index;
            }
        }
        emit(p, &body[start..], roman);
    }
}

fn fixed_space(p: &mut Paragraph, width: u32, size: Option<f32>) {
    let fixed = Flex {
        order: 0,
        weight: 1,
        limit: Some(0),
    };
    p.glue(
        Glue {
            width,
            stretch: fixed,
            shrink: fixed,
            keep: true,
        },
        size,
    );
}

// Case changes must not move the source boundaries traced by the editor.
// For example é and É are both two bytes, but ß expands to two letters.
fn capitals(text: &str) -> String {
    text.chars()
        .map(|ch| {
            let mut upper = ch.to_uppercase();
            let first = upper.next().unwrap_or(ch);
            if first.len_utf8() == ch.len_utf8() && upper.next().is_none() {
                first
            } else {
                ch
            }
        })
        .collect()
}

#[test]
fn accented_title_preserves_glyph_source_boundaries() {
    let text = "Poincaré, Maße, 研究";
    let upper = capitals(text);
    assert_eq!(upper, "POINCARÉ, MAßE, 研究");
    assert!(
        text.char_indices()
            .map(|(i, _)| i)
            .eq(upper.char_indices().map(|(i, _)| i))
    );
}
