//! Typographic roles from the English article class. A missing Roman family
//! selects the ordinary body pair. Uncovered characters fall back per run.
use super::super::texts;
use rustybuzz::ttf_parser::Face;
use yu_core::typeset::pdf::mixed::{
    Alignment, ArticleSkip, Flex, Glue, Leader, Paragraph, SlideFonts,
    book::{Book, CaptionSettings, FloatSettings, Folio, Head, Heading},
};

const PT: f32 = 72. / 72.27;

/// For plain Japanese documents, prefer the configured body pair.
/// Fall back for an entire Latin word only if a glyph is missing.
/// Keep byte offsets intact for hit testing and editor selections.
pub(super) struct Fallback<'a>([(Face<'a>, Face<'a>); 2]);

/// A literal math symbol, accent or script in prose may be absent from
/// the face selected by the article or slide class. Use the bundled faces
/// in their stable order. If none covers it, keep the diagnostic intact.
pub(super) fn complete_runs(
    bodies: &[impl AsRef<[u8]>],
    paragraphs: &mut [Paragraph],
    body: Option<f32>,
) {
    let faces: Vec<_> = bodies
        .iter()
        .map(|b| Face::parse(b.as_ref(), 0).ok())
        .collect();
    for paragraph in paragraphs {
        paragraph.fallback_runs(body, |id, cluster| {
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
    // The ordinary grid uses its configured Japanese pair, even for
    // ASCII, unless the author requests Latin Modern. The class and
    // break policy are independent of the selected Latin face.
    pub fn latin(paragraphs: &mut [Paragraph], bodies: &'a [impl AsRef<[u8]>]) {
        use unicode_script::{Script, UnicodeScript};
        let Some(faces) = bodies.get(..7).and_then(Self::new) else {
            return;
        };
        for p in paragraphs {
            p.map_text_faces(|id, cluster| {
                let Some((_, font)) = faces.0.get(id) else {
                    return id;
                };
                let latin = cluster.chars().next().is_some_and(|ch| {
                    ch.is_ascii_graphic()
                        || matches!(ch, '¼' | '½' | '¾')
                        || ch == ' '
                        || (ch.script() == Script::Latin && !matches!(ch, 'Ａ'..='Ｚ'|'ａ'..='ｚ'))
                        || matches!(ch, '–' | '—' | '“' | '”' | '‘' | '’' | '‐' | '\u{a0}')
                });
                if latin && cluster.chars().all(|ch| font.glyph_index(ch).is_some()) {
                    id + 2
                } else {
                    id
                }
            });
        }
    }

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

struct Author<'a> {
    paragraph: usize,
    start: usize,
    end: Option<usize>,
    short: Option<&'a str>,
}

pub(super) struct Article<'a> {
    pub captions: CaptionSettings,
    pub floats: FloatSettings,
    normal: u32,
    spread: f32,
    optical: SlideFonts,
    fonts: Vec<Face<'a>>,
    left_tags: bool,
    title: Option<usize>,
    summary: Option<usize>,
    short_title: Option<&'a str>,
    short_author: Option<&'a str>,
    authors: Vec<Author<'a>>,
    notes: usize,
    role: &'a str,
    next: &'a str,
    after: ArticleSkip,
    separate_skips: bool,
    paragraph_start: bool,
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
        let extended = bodies.get(7..).and_then(texts::extended_fonts);
        let optical = extended.unwrap_or_default();
        Self {
            normal: 10,
            captions: CaptionSettings::default(),
            floats: FloatSettings::default(),
            spread: 1.,
            optical,
            fonts,
            left_tags: false,
            title: None,
            summary: None,
            short_title: None,
            short_author: None,
            authors: vec![],
            notes: 0,
            role: "",
            next: "",
            after: ArticleSkip::Fixed,
            separate_skips: false,
            paragraph_start: false,
        }
    }

    pub fn set_size(&mut self, normal: f32, leading: f32) {
        if (8.0..=12.0).contains(&normal) {
            self.normal = normal.round() as u32;
            self.spread = leading / ((self.normal + 2) as f32 * PT);
        }
    }

    fn notes_size(&self) -> f32 {
        (self.normal - 2) as f32 * PT
    }

    pub(super) fn footnotes(&self) -> yu_core::typeset::pdf::mixed::footnotes::Style {
        yu_core::typeset::pdf::mixed::footnotes::Style::ams_spread(self.normal, self.spread)
    }

    fn notes_pitch(&self) -> u32 {
        let pitch = match self.normal {
            8 => 7,
            9 => 8,
            n => n,
        };
        (pitch as f32 * 1000. * PT * self.spread).round() as u32
    }

    pub(super) fn physical_size(n: f32) -> f32 {
        // Fractional sizes of LaTeX's named optical designs (ltfsstrc).
        let size = match n {
            11. => 10.95,
            14. => 14.4,
            17. => 17.28,
            21. => 20.74,
            25. => 24.88,
            _ => n,
        };
        size * PT
    }

    pub fn page_style(&self, face: usize, size: Option<f32>) -> (usize, Option<f32>) {
        let size = size.map(Self::physical_size);
        let face = if self.fonts.is_empty() || face != 0 {
            face
        } else {
            self.roman(size.unwrap_or(10. * PT))
        };
        (face, size)
    }

    fn roman(&self, size: f32) -> usize {
        self.optical.roman_face(size / PT)
    }

    fn bold(&self, size: f32) -> usize {
        self.optical.bold_face(size / PT)
    }

    // \enspace after an upright counter and the -.5em run-in skip
    // both use the quad of the body Roman face, not the heading face.
    pub(super) fn roman_quad(design: u32) -> f32 {
        let quad = match design {
            5 => 1.361133,
            6 => 1.222209,
            7 => 1.138894,
            8 => 1.062515,
            9 => 1.027771,
            12 | 14 => 0.9791565,
            17 | 21 | 25 => 0.917237,
            _ => 1.,
        };
        Self::physical_size(design as f32) * quad
    }

    fn body_quad(&self) -> f32 {
        Self::roman_quad(self.normal)
    }

    pub fn work_gap(&self, p: &mut Paragraph) {
        fixed_space(p, 500, Some(Self::roman_quad(self.normal - 2)));
        p.finish_article_label();
    }

    pub fn bysame(&self, p: &mut Paragraph) {
        // amsart.cls: \hbox to3em{\hrulefill}\thinspace in \footnotesize.
        let em = Some(Self::roman_quad(self.normal - 2));
        p.leader(fixed_glue(3000), em, Leader::Rule);
        fixed_space(p, 167, em);
    }

    pub fn item_label(&self, p: &mut Paragraph, label: &str, italic: bool) {
        let face = if italic { 2 } else { 0 };
        self.text(p, label, face, Some(self.normal as f32), None);
    }

    pub fn label_sep(&self, p: &mut Paragraph) {
        fixed_space(p, 1000, Some(5. * PT));
    }

    pub fn caption_stop(&self, p: &mut Paragraph) {
        let small_caps = if self.fonts.is_empty() { 0 } else { 5 };
        p.styled_text(
            ".",
            small_caps,
            Some(Self::physical_size(self.normal as f32)),
        );
        fixed_space(p, 500, Some(self.body_quad()));
    }

    pub fn run_in(&mut self, p: &mut Paragraph, size: Option<f32>) {
        self.role = "";
        let design = size.map_or(self.normal, |n| n as u32);
        fixed_space(p, 500, Some(Self::roman_quad(design)));
    }

    // The bibliography list measures the printable label in the note
    // font, then adds half a quad. A second digit changes every inset.
    fn label_width(&self, label: &str) -> f32 {
        let face = self.fonts.get(self.roman(self.notes_size()) - 2);
        label
            .chars()
            .map(|ch| {
                face.and_then(|font| {
                    let advance = font.glyph_hor_advance(font.glyph_index(ch)?)?;
                    Some(f32::from(advance) / f32::from(font.units_per_em()))
                })
                .unwrap_or(if ch.is_ascii_digit() { 0.5 } else { 0.28 })
            })
            .sum()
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
        } else if name == "after-proof" {
            self.after = ArticleSkip::Proof;
        } else if name == "after-theorem" {
            self.after = ArticleSkip::Theorem;
        } else if name == "separate-skips" {
            self.separate_skips = true;
        } else if name == "paragraph-start" {
            self.paragraph_start = true;
        } else {
            self.next = name;
        }
    }

    pub fn take_postskip(&mut self, p: &mut Paragraph) {
        p.article_after = std::mem::take(&mut self.after);
        p.article_separate_skips = std::mem::take(&mut self.separate_skips);
        p.article_paragraph_start = std::mem::take(&mut self.paragraph_start);
    }

    pub fn start(&mut self, index: usize, p: &mut Paragraph) {
        let first_work = self.role == "references";
        self.role = std::mem::take(&mut self.next);
        self.take_postskip(p);
        p.article_fonts(self.optical, self.role == "title");
        if let Some(label) = self.role.strip_prefix("work ") {
            p.article_skip = ArticleSkip::BibliographyItem;
            let sample = if let Some((sample, _)) = label.split_once('\t') {
                sample
            } else {
                p.block.align = Alignment::Justify;
                label
            };
            let width = self.label_width(sample) * self.notes_size()
                + 0.5 * Self::roman_quad(self.normal - 2);
            p.block.before = if first_work {
                (self.normal + 2).div_ceil(2)
            } else {
                0
            };
            p.line_pitch = std::num::NonZeroU32::new(self.notes_pitch());
            p.hanging_indent(width);
            return;
        }
        p.article_skip = match self.role {
            "author" => ArticleSkip::Author,
            "address" => ArticleSkip::Address,
            "email" => ArticleSkip::Email,
            "contents" => ArticleSkip::Contents,
            "toc" => ArticleSkip::TocEntry,
            "section" | "references" => ArticleSkip::Section,
            "subsection" | "subsubsection" => ArticleSkip::Minor,
            "theorem" => ArticleSkip::Theorem,
            "proof" => ArticleSkip::Proof,
            "caption-figure" | "plain-figure" => ArticleSkip::FigureCaption(self.captions),
            "caption-table" | "plain-table" => ArticleSkip::TableCaption(self.captions),
            _ => ArticleSkip::Fixed,
        };
        p.line_pitch = std::num::NonZeroU32::new(match self.role {
            "title" => 13_948, // 14 TeX pt
            "abstract" | "author" | "keywords" | "thanks" | "date" | "address" | "email" => {
                self.notes_pitch()
            }
            role if role.starts_with("subject ") => self.notes_pitch(),
            _ => 0,
        });
        match self.role {
            "caption-figure" | "caption-table" | "plain-figure" | "plain-table" => {
                p.block.align = Alignment::Justify;
                p.block.indent = 0;
                // The float's end isn't known until all of its rows
                // have been read. Decide which side to keep at placement.
                return;
            }
            "references" => {
                p.block.align = Alignment::Center;
                p.block.indent = 0;
                p.block.before = ((self.normal + 2) * 7 + 5) / 10;
                p.keep_whole = true;
            }
            "title" => {
                if index == 0 {
                    // AMS raises the first topskip from 10 to 42 TeX
                    // points, independent of the body line spacing.
                    p.first_ascent = (42_000. * PT).round() as u32;
                }
                self.title = Some(index);
            }
            "author" => self.authors.push(Author {
                paragraph: index,
                start: 0,
                end: None,
                short: self.short_author.take(),
            }),
            "abstract" => {
                self.summary = Some(index);
                p.article_abstract();
                p.block.align = Alignment::Justify;
                p.styled_text(
                    "Abstract.",
                    if self.fonts.is_empty() { 0 } else { 5 },
                    Some(self.notes_size()),
                );
                // The label is set by the abstract list, with a 5pt separator.
                fixed_space(p, 5000 / (self.normal - 2), Some(self.notes_size()));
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

    /// amsart encloses the complete list in a vtop, including displays.
    /// The opening role and the small-caps label only belong to its head.
    pub fn end_abstract(&mut self, paragraphs: &mut [Paragraph], indent: u32) {
        let Some(first) = self.summary.take() else {
            return;
        };
        let mut after_display = false;
        for p in paragraphs.iter_mut().skip(first + 1) {
            p.continue_abstract();
            p.line_pitch = std::num::NonZeroU32::new(self.notes_pitch());
            p.block.align = if p.display_math {
                Alignment::Center
            } else {
                Alignment::Justify
            };
            p.block.indent = if after_display || p.display_math {
                0
            } else {
                indent
            };
            after_display = p.display_math;
        }
    }

    fn credit(&mut self, index: usize, p: &mut Paragraph) {
        p.block.align = Alignment::Justify;
        p.block.indent = 12;
        if matches!(self.role, "address" | "email") {
            p.keep_whole = true;
        } else if index > 0 {
            p.bottom_at = Some((self.title.unwrap_or(0), 0));
            p.block.before = 0;
            self.footnotes().credit(p, self.notes == 0);
            self.notes += 1;
        }
        let upright = if self.fonts.is_empty() {
            0
        } else {
            self.roman(self.notes_size())
        };
        let italic = self.optical.italic.map_or(upright, |first| {
            first + self.normal.saturating_sub(9) as usize
        });
        let size = Some(self.notes_size());
        match self.role {
            "date" => p.article_date_label(italic, upright, size),
            "email" => p.article_credit_label("Email address", italic, upright, size),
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

    pub fn join_author(
        &mut self,
        p: &mut Paragraph,
        spec: &'a str,
        face: usize,
        size: Option<f32>,
    ) -> Result<&'static str, &'static str> {
        if self.role != "author" {
            return Err("author separator outside byline");
        }
        let (kind, short) = spec.split_once(' ').unwrap_or((spec, ""));
        let join = match kind {
            "more" => ", ",
            "pair" => " and ",
            "last" => ", and ",
            _ => return Err("invalid author separator"),
        };
        let at = p.byte_len();
        let previous = self.authors.last_mut().ok_or("missing first author")?;
        previous.end = Some(at);
        let paragraph = previous.paragraph;
        self.text(p, join, face, size, None);
        p.mark_author_separator(at);
        self.authors.push(Author {
            paragraph,
            start: p.byte_len(),
            end: None,
            short: (!short.is_empty()).then_some(short),
        });
        Ok(join)
    }

    pub fn finish(self, book: Option<&mut Book>, paragraphs: &mut [Paragraph]) {
        let Some(book) = book else { return };
        book.floats = self.floats;
        // Equation tags use the same optical roman design as the body.
        // In particular a right-hand tag is aligned by its advance.
        let size = Self::physical_size(book.settings.size);
        let roman = (!self.fonts.is_empty()).then(|| (self.roman(size), size));
        if roman.is_some() {
            let small = match self.normal {
                ..=9 => 6.,
                10 => 7.,
                _ => 8.,
            } * PT;
            let has_digits = |s: &str| s.contains(|c| matches!(c, '₀'..='₉'));
            let script = self.roman(small);
            for p in paragraphs.iter_mut() {
                if has_digits(p.plain_text()) || p.end_label.as_deref().is_some_and(has_digits) {
                    p.article_tag_script(size, script, small);
                }
            }
        }
        for p in paragraphs.iter_mut().filter(|p| p.end_label.is_some()) {
            p.article_tag(self.left_tags, roman);
        }
        if !matches!(book.position, Folio::Running(_)) {
            return;
        }
        if !self.fonts.is_empty() {
            book.position = Folio::Running(self.roman((self.normal - 3) as f32 * PT));
        }
        let head = |i: usize| paragraphs[i].plain_text().replace(['\n', '\u{fffc}'], " ");
        if let Some(short) = self.short_title {
            book.recto = Head::Fixed(short.to_uppercase());
        } else if let Some(i) = self.title {
            book.recto = Head::Fixed(head(i));
        }
        if !self.authors.is_empty() {
            // Use each author's own short form, or just that person's
            // printed name. A comma in a name is not an author boundary.
            let mut byline = String::new();
            for (i, author) in self.authors.iter().enumerate() {
                if i != 0 {
                    byline.push_str(if i + 1 < self.authors.len() {
                        ", "
                    } else if i == 1 {
                        " AND "
                    } else {
                        ", AND "
                    });
                }
                if let Some(short) = author.short {
                    byline.push_str(&short.to_uppercase());
                } else {
                    let text = paragraphs[author.paragraph].plain_text();
                    if let Some(name) = text.get(author.start..author.end.unwrap_or(text.len())) {
                        byline.push_str(name.replace(['\n', '\u{fffc}'], " ").trim());
                    }
                }
            }
            book.verso = Head::Fixed(byline);
        } else if let Head::Fixed(title) = &book.recto {
            book.verso = Head::Fixed(title.clone());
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
        let design = size.map_or(self.normal, |n| n as u32);
        let size = size.map(Self::physical_size);
        if p.byte_len() == 0
            && let Some(label) = self.role.strip_prefix("work ")
        {
            let (sample, mark) = label.split_once('\t').unwrap_or((label, text));
            let pad = self.label_width(sample) - self.label_width(mark);
            if pad > 0. {
                fixed_space(p, (1000. * pad).round() as u32, size);
            }
        }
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
        if self.role == "email"
            && face == 0
            && let Some(mono) = self.optical.mono
        {
            return emit(p, text, mono.at(self.notes_size() / PT));
        }
        if face == 10 && self.fonts.len() < 9 {
            return emit(p, text, 0);
        }
        if self.fonts.is_empty() || (face > 2 && face != 10) {
            return emit(p, text, if face == 2 { 0 } else { face });
        }
        let fallback = if matches!(face, 2 | 10) { 0 } else { face };
        let mut roman = match self.role {
            _ if face == 10 => self
                .optical
                .sans(size.map_or(self.normal as f32, |s| s / PT))
                .unwrap_or(10),
            _ if face == 2 || self.role == "subsubsection" => {
                let pt = size.map_or(self.normal as f32, |s| s / PT);
                self.optical.italic_face(pt).unwrap_or(2)
            }
            "caption-figure" | "caption-table" if p.byte_len() == 0 => 5,
            "section" | "references" | "address" | "contents" => 5,
            "subsection" => self.bold(size.unwrap_or(self.normal as f32 * PT)),
            _ if face == 1 => self.bold(size.unwrap_or(self.normal as f32 * PT)),
            _ => self.roman(size.unwrap_or(10. * PT)),
        };
        let mut body = text;
        if p.byte_len() == 0
            && (self.role == "toc" || target.is_none())
            && matches!(
                self.role,
                "section" | "subsection" | "subsubsection" | "toc"
            )
            && let Some((n, title)) = text.split_once(". ")
            && n.bytes()
                .all(|b| b.is_ascii_digit() || b == b'.' || b.is_ascii_uppercase())
        {
            // amsart switches \sectionname in \appendix. Only the
            // generated top-level counter has this prefix: neither a
            // bare reference nor a starred title such as "A. Notes"
            // should acquire it. The word inherits the heading face,
            // while the letter below remains upright.
            if n.len() == 1
                && n.as_bytes()[0].is_ascii_uppercase()
                && match self.role {
                    "toc" => target.is_some(),
                    "section" => matches!(&p.heading, Some(Heading::Section(s)) if s == title),
                    _ => false,
                }
            {
                emit(p, "Appendix ", roman);
            }
            // AMS separates the upright counter and the heading by an
            // unbreakable en space, regardless of the heading typeface.
            emit(
                p,
                &text[..n.len() + 1],
                if self.role == "toc" {
                    roman
                } else {
                    self.roman(size.unwrap_or(self.normal as f32 * PT))
                },
            );
            if self.role == "toc" {
                fixed_space(p, 1000, size);
            } else {
                fixed_space(p, 500, Some(Self::roman_quad(design)));
            }
            body = &text[n.len() + 2..];
        }
        let font = &self.fonts[roman - 2];
        let mut start = 0;
        let preferred = roman;
        for (index, ch) in body.char_indices() {
            let next = if ch == '\n' || font.glyph_index(ch).is_some() {
                preferred
            } else if ch == '□'
                && let Some(slot) = self.optical.symbols
                && self
                    .fonts
                    .get(slot - 2)
                    .is_some_and(|f| f.glyph_index(ch).is_some())
            {
                slot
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
    p.glue(fixed_glue(width), size);
}

fn fixed_glue(width: u32) -> Glue {
    let fixed = Flex {
        order: 0,
        weight: 1,
        limit: Some(0),
    };
    Glue {
        width,
        stretch: fixed,
        shrink: fixed,
        keep: true,
    }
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
