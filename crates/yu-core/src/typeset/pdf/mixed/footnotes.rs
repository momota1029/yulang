//! Inline marks stay in their paragraph. A note is a separate paragraph
//! anchored to that mark, so it follows line breaks and page/column cuts.
use super::{NonZeroU32, Paragraph};
use std::ops::Range;

const PT: f32 = 72. / 72.27;

#[derive(Clone, Copy, PartialEq)]
pub struct Style {
    body: f32,
    pitch: f32,
    kind: Kind,
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Ams(f32),
    Standard(u8),
    Japanese { em: f32, zw: f32 },
}

#[derive(Clone, Default, PartialEq)]
pub(super) struct Marks {
    raised: Vec<(Range<usize>, f32)>,
    pub(super) body: Option<Style>,
    script_gap: f32,
    // A title mark is an \rlap on the title, an \llap in the note.
    title_symbols: Vec<(Range<usize>, f32, f32)>,
}

impl Marks {
    pub(super) fn title_symbol(&self, byte: usize) -> Option<(f32, f32)> {
        self.title_symbols
            .iter()
            .find(|(r, _, _)| r.contains(&byte))
            .map(|(r, width, step)| (*width, if r.start == byte { 0. } else { *step }))
    }

    // A Japanese footnote mark is one superscript box. Neither edge
    // receives xkanjiskip. The last digit includes TeX's scriptspace.
    pub(super) fn japanese(&self, byte: usize) -> Option<usize> {
        if self.script_gap == 0. {
            return None;
        }
        let i = self.raised.partition_point(|(r, _)| r.end <= byte);
        let (range, _) = self.raised.get(i)?;
        range.contains(&byte).then_some(range.end)
    }

    pub(super) fn advance(&self, bytes: &Range<usize>, size: f32) -> Option<f64> {
        let end = self.japanese(bytes.start)?;
        if let Some((width, _)) = self.title_symbol(bytes.start) {
            return Some(if bytes.end == end {
                f64::from(width / size)
            } else {
                0.
            });
        }
        // All digits and the asterisk have the same advance in each
        // optical design. Retain it with the 7pt fallback as well.
        let width = if self.body.is_some() { 0.611 } else { 0.569 };
        Some(
            width
                + if bytes.end == end {
                    f64::from(self.script_gap / size)
                } else {
                    0.
                },
        )
    }

    pub(super) fn raise(&self, text: &str, byte: usize) -> f32 {
        // A manuscript may have many notes in a single paragraph.
        let i = self.raised.partition_point(|(r, _)| r.end <= byte);
        if let Some((range, raise)) = self.raised.get(i)
            && range.contains(&byte)
        {
            // jsclasses lowers the asterisk by half an ex.
            if text.as_bytes()[byte] == b'*' {
                raise - 0.2153
            } else {
                *raise
            }
        } else {
            0.
        }
    }
}

impl Style {
    pub fn ams(size: u32) -> Self {
        Self::ams_spread(size, 1.)
    }

    pub fn ams_spread(size: u32, spread: f32) -> Self {
        let n = size.clamp(8, 12);
        let pitch = if n < 10 { n - 1 } else { n };
        Self {
            body: (n - 2) as f32 * PT,
            pitch: pitch as f32 * PT * spread,
            kind: Kind::Ams(if n == 11 { 10.95 * PT } else { n as f32 * PT }),
        }
    }

    /// amsart uses the same insertion for unnumbered front matter and
    /// marked footnotes. Only the latter have an inline superscript.
    pub fn credit(self, note: &mut Paragraph, first: bool) {
        note.article_note(first);
        note.marks.get_or_insert_with(Default::default).body = Some(self);
        self.pitch(note);
    }

    pub fn standard(size: u8) -> Self {
        let size = size.clamp(10, 12);
        let pitch = [9.5, 11., 12.][usize::from(size - 10)] * PT;
        Self {
            body: f32::from(size - 2) * PT,
            pitch,
            kind: Kind::Standard(size),
        }
    }

    pub(super) fn japanese(em: f32, zw: f32, columns: bool) -> Self {
        Self {
            body: 0.8 * em,
            pitch: if columns { 0.95 * em } else { 1.1 * em },
            kind: Kind::Japanese { em, zw },
        }
    }

    pub fn design(self) -> f32 {
        match self.kind {
            Kind::Ams(_) => (self.body / PT).round(),
            _ => 8.,
        }
    }

    /// Add an internal link to the owning paragraph, and a matching
    /// raised label before the note's inline content.
    pub fn mark(
        self,
        owner: &mut Paragraph,
        note: &mut Paragraph,
        number: NonZeroU32,
        destination: usize,
        roman: bool,
    ) {
        let mut mark = number.to_string();
        let face = if roman { 6 } else { 0 };
        let (outer, inner, outer_raise, inner_raise, indent) = match self.kind {
            Kind::Japanese { em, zw } => {
                mark.insert(0, '*');
                let width = 0.8 * zw;
                note.hanging_indent(3. * width);
                // At exactly 8pt LaTeX declares a 6pt script. Scaled
                // body sizes use the default 70% math size instead.
                let inner = if (em - 10. * PT).abs() < 0.01 {
                    6.
                } else {
                    5.6
                };
                let digits = (number.ilog10() + 2) as f32;
                let size = inner * em / 10.;
                (
                    7.,
                    inner,
                    0.36289 / 0.7,
                    0.35292 * self.body / size,
                    (2.7 * width - 0.611 * digits * size - 0.5 * PT).max(0.),
                )
            }
            Kind::Standard(size) => {
                let body = [10., 10.95, 12.][usize::from(size - 10)] * PT;
                let inner = if size == 12 { 7. } else { 6. };
                let outer = if size == 10 { 7. } else { 8. };
                (
                    7.,
                    6.,
                    0.363 * body / (outer * PT),
                    0.42 * self.body / (inner * PT),
                    (1.8 * self.body - 0.58 * (number.ilog10() + 1) as f32 * inner * PT).max(0.),
                )
            }
            Kind::Ams(body) => {
                let marker = if body >= 12. * PT { 7. * PT } else { 6. * PT };
                (
                    marker,
                    marker,
                    0.387 * body / marker,
                    0.387 * self.body / marker,
                    12. * PT,
                )
            }
        };
        let a = owner.byte_len();
        owner.reference(&mark, face, Some(outer), destination);
        let marks = owner.marks.get_or_insert_with(Default::default);
        marks.raised.push((a..a + mark.len(), outer_raise));
        let script_gap = if let Kind::Japanese { zw, .. } = self.kind {
            marks.script_gap = 0.5 * PT;
            // \@makefntext right-aligns the label in a 3zw margin
            // with 0.3zw between the number and the first character.
            marks.script_gap + 0.3 * 0.8 * zw
        } else {
            0.
        };
        note.composition.indent = Some(indent);
        note.styled_text(&mark, face, Some(inner));
        note.marks = Some(Box::new(Marks {
            raised: vec![(0..mark.len(), inner_raise)],
            body: Some(self),
            script_gap,
            ..Marks::default()
        }));
        self.pitch(note);
    }

    pub(super) fn thanks(
        self,
        owner: &mut Paragraph,
        note: &mut Paragraph,
        mark: &str,
        title: bool,
        destination: usize,
    ) {
        // jsclasses hangs every line at 3zw. In article.cls the 1.8em
        // label box occurs only on the first line, at \footnotesize.
        let (unit, margin, gap, inner, sup) = match self.kind {
            Kind::Japanese { em, zw } => {
                let zw = 0.8 * zw;
                note.hanging_indent(3. * zw);
                (em / 10., 3. * zw, 0.3 * zw, 6., 0.35292)
            }
            Kind::Standard(size) => {
                // cmr quad and cmsy sup2 for 8, 9 and 10pt respectively.
                let (quad, script, sup) = match size {
                    10 => (1.062515, 6., 0.35292),
                    11 => (1.027771, 6., 0.42481),
                    _ => (1., 7., 0.36289),
                };
                (PT, 1.8 * quad * self.body, 0., script, sup)
            }
            Kind::Ams(_) => return,
        };
        // The mark adds no width to either centered line. The 12pt
        // standard class takes the next larger pair from fontmath.ltx.
        let (base, outer) = match (title, self.kind) {
            (true, Kind::Standard(12)) => (20.74, 14.4),
            (false, Kind::Standard(12)) => (14.4, 10.),
            (true, _) => (17.28, 12.),
            (false, _) => (12., 8.),
        };
        let start = owner.byte_len();
        owner.reference(mark, 6, Some(outer), destination);
        let m = owner.marks.get_or_insert_with(Default::default);
        let bytes = start..start + mark.len();
        m.raised.push((bytes.clone(), 0.36289 * base / outer));
        m.script_gap = 0.5 * unit;
        // Text companion advances. A doubled mark advances by one
        // glyph internally, but its whole title box is zero width.
        let glyph = |size: f32| {
            let (star, pilcrow, dagger) = match size as u8 {
                6 => (0.611, 0.741, 0.546),
                7 => (0.569, 0.692, 0.508),
                8 => (0.531, 0.649, 0.472),
                10 => (0.500, 0.611, 0.444),
                12 => (0.489, 0.598, 0.435),
                _ => (0.476, 0.582, 0.423),
            };
            match mark.chars().next() {
                Some('∗' | '‖') => star,
                Some('¶') => pilcrow,
                _ => dagger,
            }
        };
        m.title_symbols.push((bytes, 0., glyph(outer)));
        let step = glyph(inner) * inner * unit;
        let width = gap + m.script_gap + step * mark.chars().count() as f32;
        note.composition.indent = Some(margin - width);
        note.styled_text(mark, 6, Some(inner));
        note.marks = Some(Box::new(Marks {
            raised: vec![(0..mark.len(), sup * self.body / (inner * unit))],
            body: Some(self),
            script_gap: m.script_gap,
            title_symbols: vec![(0..mark.len(), width, glyph(inner))],
        }));
        self.pitch(note);
    }

    pub(super) fn pitch(self, note: &mut Paragraph) {
        note.line_pitch = NonZeroU32::new((self.pitch * 1000.).round() as u32);
    }

    // Reserve the insertion skip once for each page/column with footnotes.
    pub(super) fn skip(self) -> u32 {
        let skip = match self.kind {
            Kind::Ams(_) => 7. * PT,
            // jsclasses sets \skip\footins to 16 scaled points. Its
            // stretch and shrink participate in single-column page cuts.
            Kind::Japanese { em, .. } => 1.6 * em,
            Kind::Standard(n) => [9., 10., 10.8][usize::from(n - 10)] * PT,
        };
        (skip * 1000.).round() as u32
    }

    pub(super) fn strut(self) -> (u64, u64) {
        (
            (0.7 * self.pitch * 1000.).round() as u64,
            (0.3 * self.pitch * 1000.).round() as u64,
        )
    }

    // amsart measures \footnotesep from the height of M$^1$ at the
    // footnote design size. That stays fixed when linespread changes.
    fn separation(self) -> u64 {
        let n = self.design() as usize;
        super::tex_pitch([5740, 6240, 6690, 7690, 8140][n.clamp(6, 10) - 6])
    }

    pub(super) fn insertion_strut(self, single: bool) -> (u64, u64) {
        let (up, down) = self.strut();
        if matches!(self.kind, Kind::Ams(_)) {
            // A final strut terminates the last line, even for a
            // one-line credit. The opening rule belongs to line one.
            (self.separation().max(if single { up } else { 0 }), down)
        } else {
            (up, down)
        }
    }

    // \footnoterule enters the output box after the cut. The page
    // builder only saw \skip\footins and the notes themselves.
    pub(super) fn rule_height(self) -> u64 {
        if matches!(self.kind, Kind::Ams(_)) {
            super::tex_pitch(11_000) - self.separation()
        } else {
            0
        }
    }

    // LaTeX subtracts the last box's depth in \@makecol.
    pub(super) fn final_depth(self) -> u64 {
        self.strut().1
    }

    pub(super) fn rule(self, width: f32, ascent: u64, single: bool) -> (f32, f32, f32) {
        match self.kind {
            Kind::Ams(_) => {
                // Anchor the rule to the top of the insertion. The
                // final strut of a one-line note (or a tall first line)
                // can raise the first box above \footnotesep.
                let height = ascent.max(self.insertion_strut(single).0);
                let above = (self.rule_height() + height) as f32 * 0.001 + 0.4 * PT;
                (above, 60. * PT, 0.4 * PT)
            }
            Kind::Japanese { em, .. } => (0.7 * self.pitch + 0.30 * em, 0.4 * width, 0.04 * em),
            Kind::Standard(_) => (0.7 * self.pitch + 3. * PT, 0.4 * width, 0.4 * PT),
        }
    }
}
