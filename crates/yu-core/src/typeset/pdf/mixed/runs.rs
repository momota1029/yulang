//! Resolve font-local advances into the common coordinates of the first
//! body font. Keep the original cluster ranges and the font used to shape
//! each run so painting never needs to consult the manuscript again.
use super::{
    Alignment, Error, Geometry, GlyphId, Glyphs, KrillaGlyph, NonZeroU32, Object, Paragraph,
    QuarterEm, Row, Shaper, label, spacing, typeset,
};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Content {
    Text,
    Object(Object),
    Page(usize),
    Grid,
    Glue(usize),
}

// These spans can share a face with adjacent text. A typewriter word
// breaks differently from a path, and emphasis can switch the Japanese
// family in the middle of an otherwise italic Latin run.
#[derive(Clone, Copy, Default, PartialEq)]
pub(super) enum TextForm {
    #[default]
    Ordinary,
    Typewriter,
    Emphasis,
    BoxedReference,
    ClaimReference,
    CitationMark,
    /// Last box of an inline formula, distinct from an interior cut
    /// or an unrelated inline picture.
    MathEnd,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) struct Run {
    pub points: Option<super::FontPoints>,
    pub form: TextForm,
    pub start: usize,
    pub face: usize,
    pub size: Option<f32>,
    pub content: Content,
}

impl Run {
    pub(super) fn typewriter(&self) -> bool {
        self.form == TextForm::Typewriter
    }

    pub(super) fn boxed_reference(&self) -> bool {
        matches!(self.form, TextForm::BoxedReference | TextForm::CitationMark)
    }
}

impl Paragraph {
    /// Keep newly appended words in an ordinary typewriter face together.
    /// Font fallback and script sizing may already have split this span.
    pub fn typewriter_from(&mut self, start: usize) {
        self.form_from(start, TextForm::Typewriter);
    }

    /// Keep explicit emphasis separate from ordinary italic text.
    pub fn emphasis_from(&mut self, start: usize) {
        self.form_from(start, TextForm::Emphasis);
    }

    /// The tag produced by \eqref or a bibliography mark is packed before line adjustment.
    /// Keep the original text and link ranges for selection.
    pub fn boxed_reference_from(&mut self, start: usize) {
        self.form_from(start, TextForm::BoxedReference);
    }

    /// A named claim link ends with hyperref's empty box.
    pub fn claim_reference_from(&mut self, start: usize) {
        self.form_from(start, TextForm::ClaimReference);
    }

    /// Keep the marks of a bracketed manual citation distinct from
    /// equation numbers, bare links and an optional locator.
    pub fn boxed_bibliography_from(&mut self, start: usize) {
        if self.text.get(..start).is_some_and(|s| {
            s.ends_with('[')
                || s.ends_with(", ")
                    && self.runs[..self.runs.partition_point(|r| r.start < start - 2)]
                        .last()
                        .is_some_and(|r| r.form == TextForm::CitationMark)
        }) {
            self.form_from(start, TextForm::CitationMark);
        } else {
            self.boxed_reference_from(start);
        }
    }

    pub(super) fn citation_gap(&self, at: usize) -> bool {
        if !self.text.get(..at).is_some_and(|s| s.ends_with(','))
            || self.text.as_bytes().get(at) != Some(&b' ')
        {
            return false;
        }
        let mark = |r: &Run| r.form == TextForm::CitationMark;
        self.runs[..self.runs.partition_point(|r| r.start < at - 1)]
            .last()
            .is_some_and(mark)
            && self.runs[self.runs.partition_point(|r| r.start <= at)..]
                .first()
                .is_some_and(|r| r.start == at + 1 && mark(r))
    }

    /// A BibTeX link includes the surrounding brackets and any locator.
    /// Only the mark in \@cite@ofmt is inside the horizontal box.
    pub fn boxed_citation_from(&mut self, start: usize, label: &str) {
        let Some(mark) = label.strip_prefix('[').and_then(|s| s.strip_suffix(']')) else {
            return;
        };
        let Some(text) = self.text.get(start..).and_then(|s| s.strip_prefix('[')) else {
            return;
        };
        if !mark.is_empty() && text.starts_with(mark) {
            let first = start + 1;
            self.form_from(first, TextForm::BoxedReference);
            self.form_from(first + mark.len(), TextForm::Ordinary);
        }
    }

    fn form_from(&mut self, start: usize, form: TextForm) {
        if start >= self.text.len() || !self.text.is_char_boundary(start) {
            return;
        }
        let Some(mut first) = self
            .runs
            .partition_point(|r| r.start <= start)
            .checked_sub(1)
        else {
            return;
        };
        if self.runs[first..]
            .iter()
            .any(|r| r.content != Content::Text)
        {
            return;
        }
        let run = self.runs[first];
        if run.start < start {
            first += 1;
            self.runs.insert(first, Run { start, ..run });
        }
        for r in &mut self.runs[first..] {
            r.form = form;
        }
    }

    /// A reference name with an automatically changed initial has a TeX
    /// group around that letter. Keep the bytes and link range intact, but
    /// prevent ligatures and kerning across the two group boundaries.
    pub fn isolate_initial(&mut self, start: usize) {
        use unicode_segmentation::UnicodeSegmentation;
        let Some(cluster) = self
            .text
            .get(start..)
            .and_then(|s| s.graphemes(true).next())
        else {
            return;
        };
        let end = start + cluster.len();
        let next = self.runs.partition_point(|r| r.start <= start);
        // Only split newly appended text. Reservations in earlier runs
        // refer to run numbers, which must remain stable.
        if next == 0
            || self.runs[next - 1..]
                .iter()
                .any(|r| !matches!(r.content, Content::Text))
        {
            return;
        }
        let run = self.runs[next - 1];
        if end < self.runs.get(next).map_or(self.text.len(), |r| r.start) {
            self.runs.insert(next, Run { start: end, ..run });
        }
        if start > run.start {
            self.runs.insert(next, Run { start, ..run });
        }
    }

    /// Apply font fallback after the class has selected its final faces.
    /// Keep each grapheme together, retain byte-based links and colors, and
    /// update the run numbers used for page and deferred text reservations.
    pub fn fallback_faces(&mut self, choose: impl FnMut(usize, &str) -> usize) {
        self.fallback_runs(None, choose)
    }

    /// With a known body size, give literal numeric subscripts a script
    /// run. Picture labels already have their script size from the slide.
    pub fn fallback_runs(&mut self, body: Option<f32>, choose: impl FnMut(usize, &str) -> usize) {
        self.choose_faces(body, false, choose);
    }

    /// Reassign a script in a mixed-language paragraph, including ASCII.
    /// Object, link, script and color ranges still address the same bytes.
    pub fn map_text_faces(&mut self, choose: impl FnMut(usize, &str) -> usize) {
        self.choose_faces(None, true, choose);
    }

    fn choose_faces(
        &mut self,
        body: Option<f32>,
        include_ascii: bool,
        mut choose: impl FnMut(usize, &str) -> usize,
    ) {
        use unicode_segmentation::UnicodeSegmentation;
        let mut changes = Vec::new();
        let picture = self.slide_format.is_some_and(|s| s.label.is_some());
        for (i, run) in self.runs.iter().enumerate() {
            if !matches!(run.content, Content::Text) {
                continue;
            }
            let end = self.runs.get(i + 1).map_or(self.text.len(), |r| r.start);
            let text = &self.text[run.start..end];
            if !include_ascii && text.is_ascii() {
                continue;
            }
            let mut current = (run.face, run.size);
            for (offset, cluster) in text.grapheme_indices(true) {
                let next = if !include_ascii && cluster.is_ascii() {
                    (run.face, run.size)
                } else if label::subscript(cluster) && (picture || body.is_some()) {
                    if picture {
                        (run.face, run.size)
                    } else if let Some(script) = self.composition.tag_script {
                        (script.face, Some(script.size))
                    } else {
                        (run.face, run.size.or(body).map(|s| 0.7 * s))
                    }
                } else {
                    (choose(run.face, cluster), run.size)
                };
                if next != current {
                    changes.push((i, run.start + offset, next));
                    current = next;
                }
            }
        }
        if changes.is_empty() {
            return;
        }
        let old = std::mem::take(&mut self.runs);
        self.runs.reserve(old.len() + changes.len());
        let mut changes = changes.into_iter().peekable();
        for (i, run) in old.into_iter().enumerate() {
            if let Content::Page(slot) = run.content {
                self.slots[slot].run = self.runs.len();
            }
            self.runs.push(run);
            while let Some((_, start, (face, size))) = changes.next_if(|c| c.0 == i) {
                let updated = Run {
                    start,
                    face,
                    size,
                    ..run
                };
                if start == run.start {
                    *self.runs.last_mut().unwrap() = updated;
                } else {
                    self.runs.push(updated);
                }
            }
        }
    }
}

pub(super) struct InlineFrame {
    pub bytes: std::ops::Range<usize>,
    /// A filled box carries the optional LaTeX strut flag.
    pub fill: Option<bool>,
    pub up: u64,
    pub down: u64,
}

pub(super) struct Link {
    pub glyphs: std::ops::Range<usize>,
    pub target: super::Hyperlink,
    // Japanese justification can add inter-script space to the last
    // glyph's advance. It belongs to neither side of the link.
    pub trailing: u64,
}

#[cfg_attr(test, derive(Default))]
pub(super) struct Shaped {
    // First left and last right edge, in body ems. A display follows
    // the actual broken line, even for an indented paragraph.
    pub edges: [f32; 2],
    pub hyphens: Vec<(usize, std::sync::Arc<KrillaGlyph>)>,
    pub wrapped: Option<Box<super::equations::Wrapped>>,
    pub glyphs: Glyphs,
    pub grid: Option<super::grid::Grid>,
    pub reserved: Vec<super::Extent>,
    pub owners: Vec<usize>,
    pub links: Vec<Link>,
    pub label: Option<(super::japanese::decoration::Line<String>, u64)>,
    pub tag_offset: f32,
    pub alignment_extra: f32,
    pub colors: Vec<(usize, [u8; 3])>,
    // Byte bounds and measured ascent/depth, including the frame padding.
    pub frames: Vec<InlineFrame>,
}

impl Shaped {
    fn append<'a>(
        &mut self,
        run: Run,
        shaper: &mut Shaper<'_, 'a>,
        index: usize,
        bytes: std::ops::Range<usize>,
        text: &'a str,
        em: f64,
    ) -> Result<(), Error> {
        let g = &mut self.glyphs;
        let first = g.items.len();
        let base = g.position(first);
        if !matches!(run.content, Content::Text) {
            let advance = match run.content {
                Content::Glue(_) => 0.,
                Content::Object(obj) => f64::from(obj.width) * em / 1000.,
                Content::Grid => {
                    self.grid.as_ref().ok_or(Error::Geometry)?.width as f64 * em
                        / f64::from(shaper.face.units_per_em())
                }
                Content::Page(slot) => {
                    self.reserved[slot].width as f64 * em / f64::from(shaper.face.units_per_em())
                }
                Content::Text => unreachable!(),
            }
            .ceil() as u64;
            // The text shaper rejects glyph 0. Objects and glue share a
            // placeholder that is never painted as PDF text.
            g.items.push(KrillaGlyph::new(
                GlyphId::new(0),
                0.,
                0.,
                0.,
                0.,
                bytes,
                None,
            ));
            g.ends
                .push(base.checked_add(advance).ok_or(Error::Overflow)?);
        } else {
            shaper.append(g, index, bytes.start, &text[bytes])?;
            let scale = em / f64::from(shaper.face.units_per_em());
            if scale != 1. {
                for end in &mut g.ends[first..] {
                    let local = ((*end - base) as f64 * scale).round() as u64;
                    *end = base.checked_add(local).ok_or(Error::Overflow)?;
                }
            }
        }
        Ok(())
    }
}

// Work in thousandths of a point until painting. In particular, rounding
// 8.8 pt and 1.2 pt up independently must not cost the last line.
fn cell(size: f32, ascent: u16) -> (f64, f64) {
    (
        f64::from(size) * f64::from(ascent),
        f64::from(size) * f64::from(1000 - ascent),
    )
}

// Two adjacent displays use the depth of one and height of the next.
// Round their total once, so repeated boxes advance by their full
// measured size without gaining two fractional units at each baseline.
fn vertical_extent(p: &Paragraph, up: f64, down: f64) -> (u64, u64) {
    if p.display_math && p.slide.is_none() && (p.article_ink || p.composition.enabled) {
        let above = up.round() as u64;
        (above, ((up + down).round() as u64).saturating_sub(above))
    } else {
        (up.ceil() as u64, down.ceil() as u64)
    }
}

#[test]
fn a_tex_display_rounds_its_extent_without_rounding_both_halves_up() {
    let mut p = Paragraph {
        display_math: true,
        ..Paragraph::default()
    };
    assert_eq!(vertical_extent(&p, 1234.6, 345.6), (1235, 346));
    p.article_ink = true;
    assert_eq!(vertical_extent(&p, 1234.6, 345.6), (1235, 345));
    p.article_ink = false;
    p.composition.enabled = true;
    assert_eq!(vertical_extent(&p, 1234.4, 345.4), (1234, 346));
    p.display_math = false;
    assert_eq!(vertical_extent(&p, 1234.4, 345.4), (1235, 346));
}

// An author can also supply a hyphen in a compound. Require both
// halves to be adjacent. A dash or an explicit newline is a different
// break, even if the visible end of the line happens to be a hyphen.
pub(super) fn continues_word(text: &str, next: usize) -> bool {
    let (head, tail) = text.split_at(next);
    head.strip_suffix(['-', '‐'])
        .and_then(|s| s.chars().next_back())
        .is_some_and(|c| c.is_alphanumeric() || c == '\u{fffc}')
        && tail.starts_with(char::is_alphanumeric)
}

#[test]
fn citation_gaps_only_separate_keys_in_brackets() {
    let mut p = Paragraph::default();
    for (prefix, key) in [
        ("", "7"),
        (", ", "8"),
        (" [", "9"),
        (", ", "10"),
        (", ", "11"),
    ] {
        p.styled_text(prefix, 0, None);
        let start = p.byte_len();
        p.styled_text(key, 0, None);
        p.boxed_bibliography_from(start);
        assert!(p.runs.last().unwrap().boxed_reference());
    }
    p.styled_text(", p. 7]", 0, None);
    assert_eq!(p.plain_text(), "7, 8 [9, 10, 11, p. 7]");
    let gaps: Vec<_> = (0..p.byte_len()).filter(|&n| p.citation_gap(n)).collect();
    assert_eq!(gaps, [8, 12]);
}

#[test]
fn typewriter_does_not_change_adjacent_code_or_fallback_faces() {
    let mut p = Paragraph::default();
    p.styled_text("example/", 10, None);
    let start = p.byte_len();
    p.styled_text("λ:a-only", 10, None);
    p.typewriter_from(start);
    p.styled_text("/more", 10, None);
    p.fallback_faces(|face, text| if text == "λ" { 9 } else { face });
    let runs: Vec<_> = p
        .runs
        .iter()
        .map(|r| (r.start, r.face, r.typewriter()))
        .collect();
    assert_eq!(
        runs,
        [
            (0, 10, false),
            (8, 9, true),
            (10, 10, true),
            (17, 10, false)
        ]
    );
    assert_eq!(p.plain_text(), "example/λ:a-only/more");
}

#[test]
fn compound_hyphens_bind_the_word_across_pages_but_not_dashes_or_hard_breaks() {
    for (before, after) in [
        ("finite-", "dimensional"),
        ("L2‐", "norm"),
        ("é-", "x"),
        ("\u{fffc}-", "Lipschitz"),
    ] {
        assert!(continues_word(&format!("{before}{after}"), before.len()));
    }
    for (before, after) in [
        ("-", "item"),
        ("A--", "B"),
        ("A–", "B"),
        ("A—", "B"),
        ("A-", " B"),
        ("A-\n", "B"),
        ("A-", ""),
    ] {
        assert!(!continues_word(&format!("{before}{after}"), before.len()));
    }
}

// When the page builder must keep a divided word on the same sheet,
// n consecutive divisions bind n+1 lines. Even an empty sheet must be
// able to hold that chain. A finite broken penalty imposes no such limit.
pub(super) fn division_limit(p: &Paragraph, geo: &Geometry<'_>) -> u32 {
    let limit = geo.breaks.line_settings.hyphen_limit.unwrap_or(u32::MAX);
    if geo.breaks.broken_penalty < 10_000 || p.slide.is_some() || p.keep_whole {
        return limit;
    }
    let rows = match p.line_pitch {
        None => geo.rows.get(),
        Some(pitch) => {
            let height = (geo.height as f64 * f64::from(geo.settings.leading)) as u64;
            1 + (height
                .saturating_sub(u64::from(pitch.get()).min((geo.settings.size * 1000.) as u64))
                / u64::from(pitch.get())) as u32
        }
    };
    limit.min(rows.saturating_sub(1))
}

pub(super) fn prepare<'a>(
    p: &'a Paragraph,
    index: usize,
    shapers: &mut [Shaper<'_, 'a>],
    geo: &Geometry<'_>,
    marker: Option<&super::list::Marker<'_>>,
    budget: &mut usize,
    rows: &mut Vec<Row>,
) -> Result<(Shaped, NonZeroU32), Error> {
    reflow(
        p,
        index,
        shapers,
        geo,
        marker,
        budget,
        rows,
        Vec::new(),
        None,
    )
}

pub(super) fn reflow<'a>(
    p: &'a Paragraph,
    index: usize,
    shapers: &mut [Shaper<'_, 'a>],
    geo: &Geometry<'_>,
    marker: Option<&super::list::Marker<'_>>,
    budget: &mut usize,
    rows: &mut Vec<Row>,
    mut reserved: Vec<super::Extent>,
    flow: Option<&mut super::slides::Flow>,
) -> Result<(Shaped, NonZeroU32), Error> {
    let base = f64::from(shapers[0].face.units_per_em());
    let mut grid = None;
    let initial = reserved.is_empty();
    reserved.resize(p.slots.len(), super::Extent::default());
    let mut dims = Vec::with_capacity(p.runs.len());
    let frames: Vec<_> = p.composition.frames().collect();
    for run in &p.runs {
        let size = if let Some(gap) = p.composition.number_gap
            && matches!(run.content, Content::Glue(_))
        {
            // The glue between the label and the program is one em at
            // this size. A zero gap still needs a finite shaping scale.
            gap.max(0.001)
        } else if matches!(run.content, Content::Glue(_))
            && frames.iter().any(|f| {
                f.fill.is_some()
                    && (f.bytes.start == run.start
                        || f.bytes.end == run.start + '\u{fffc}'.len_utf8())
            })
        {
            // The two 0.3em glue nodes use the same padding as the
            // background above and below the baseline.
            p.composition.colorbox_em()
        } else {
            run.size.unwrap_or(geo.settings.size)
        };
        let em = base * f64::from(size) / f64::from(geo.settings.size);
        if !em.is_finite() || em <= 0. || em > u32::MAX as f64 {
            return Err(Error::Geometry);
        }
        let (up, down) = if let Content::Glue(_) = run.content {
            (0., 0.)
        } else if let Content::Object(obj) = run.content {
            let [up, down] = if let Some(edges) = p.display_bounds
                && p.display_math
                && p.slide.is_none()
                && (p.article_ink || p.composition.enabled)
            {
                edges.map(|v| f64::from(v) / 1000.)
            } else {
                [f64::from(obj.up), f64::from(obj.down)]
            };
            (up * f64::from(size), down * f64::from(size))
        } else if let Content::Page(i) = run.content
            && (p.article_ink
                || matches!(p.slots[i].kind, super::ReservationKind::Deferred(_))
                || p.composition.enabled && p.slide_format.is_none())
        {
            // Both AMS and jsclasses use the height of the page digits. A full
            // ascender/descender pair can force lineskip on every entry.
            if initial {
                let shaper = shapers.get_mut(run.face).ok_or(Error::Font)?;
                reserved[i] = super::deferred::measure(shaper, size, &p.slots[i].sample)?;
            }
            (reserved[i].up as f64, reserved[i].down as f64)
        } else if let (Some(ascent), Content::Text) = (geo.frame.map(|f| f.ascent), run.content) {
            shapers.get(run.face).ok_or(Error::Font)?;
            // JFM cells apply to Japanese text. For a Latin run TeX
            // measures the glyph, not a full-width ideographic cell.
            if p.article_ink
                || p.composition.enabled
                    && (p.composition.ink_metrics
                        || run.face >= 2
                        || p.composition.separator(run.start))
            {
                (0., 0.)
            } else {
                cell(size, ascent)
            }
        } else {
            let face = &shapers.get(run.face).ok_or(Error::Font)?.face;
            if initial && let Content::Page(i) = run.content {
                let (_, width) = shapers[run.face].label(&p.slots[i].sample)?;
                if width == 0 {
                    return Err(Error::Furniture("empty page slot".into()));
                }
                reserved[i].width = width;
            }
            let mut extra = 0;
            if let Content::Grid = run.content {
                let cells = super::grid::Grid::shape(&p.cells, &shapers[run.face], size)?;
                extra = cells.extra_height;
                grid = Some(cells);
            }
            let factor = 1000. * f64::from(size) / f64::from(face.units_per_em());
            (
                factor * f64::from(face.ascender()),
                factor * (extra as f64 - f64::from(face.descender())),
            )
        };
        let (up, down) = vertical_extent(p, up, down);
        dims.push((em, up, down));
    }
    p.measure_proof_boxes(&mut dims, f64::from(geo.scale));
    if (p.end_label.is_some() || !p.multline.is_empty() || p.equation.is_some())
        && !matches!(
            p.runs.as_slice(),
            [Run {
                content: Content::Object(_),
                ..
            }]
        )
    {
        return Err(Error::Furniture(
            "a right label requires a single display".into(),
        ));
    }
    let mut shaped = Shaped {
        tag_offset: 0.,
        alignment_extra: 0.,
        frames,
        edges: [0.; 2],
        hyphens: vec![],
        wrapped: None,
        grid,
        reserved,
        links: Vec::with_capacity(p.references.len()),
        label: p
            .end_label
            .as_ref()
            .map(|text| p.display_label(text, shapers, geo))
            .transpose()?,
        glyphs: Glyphs {
            trim_open: geo.frame.is_some_and(|f| f.trim_open),
            ..Glyphs::default()
        },
        owners: vec![],
        colors: Vec::with_capacity(p.colors.len()),
    };
    let mut area = flow.zip(p.slide.as_deref()).map(|(flow, s)| {
        flow.begin(
            *s,
            geo.scale,
            p.block.before,
            p.line_pitch,
            p.display_math.then(|| {
                p.runs
                    .first()
                    .and_then(|r| r.size)
                    .unwrap_or(geo.settings.size)
            }),
        )
    });
    // The themed stack owns the final height check. Its natural size
    // can exceed the sheet before shrinkable skips are taken up.
    if p.slide_format.is_some_and(|s| s.themed())
        && let Some(area) = &mut area
    {
        area.measure_frame();
    }
    let full = area.as_ref().map_or(geo.width.get(), |a| a.units(geo));
    // A TeX l/c/r cell is one unbroken box. Measure it before applying
    // the table's scale (down to 5%), even if this one cell alone is
    // wider than the sheet. Paragraph and X columns still wrap.
    let full = if p.composition.natural_column() {
        full.saturating_mul(20)
    } else {
        full
    };
    let full = p
        .composition
        .column_width()
        .map_or(full, |w| ((w / geo.scale).round() as u32).min(full));
    let side = (f64::from(p.composition.side.unwrap_or(p.side_inset as f32)) / f64::from(geo.scale))
        .round() as u32;
    let mut right = if p.composition.left_only { 0 } else { side };
    let continuation = if p.composition.hanging { side } else { 0 };
    let mut side = side;
    if !p.callouts.is_empty() {
        let (left_pad, right_pad) = super::callout::insets(p);
        side = side
            .checked_add((left_pad / geo.scale).round() as u32)
            .ok_or(Error::Geometry)?;
        right = right
            .checked_add((right_pad / geo.scale).round() as u32)
            .ok_or(Error::Geometry)?;
    }
    let mut display_shift = 0;
    let list = p.composition.list_display();
    let single = p.callouts.is_empty() && p.multicol.is_none() && area.is_none();
    let full = if (geo.display_margin != 0 || geo.display_shift != 0)
        && p.display_math
        && p.slide.is_none()
        && ((!list && side == 0) || (list && single && p.equation.is_some()))
        && right == 0
        && marker.is_none()
        && shaped.frames.is_empty()
        && (shaped.label.is_none() || p.tagged_equation())
        && p.composition.full_display()
    {
        if let Some(eq) = &p.equation {
            // Use the right margin first. Only an unnumbered equation
            // can borrow the minimum remaining distance from the left.
            // A multi-line fallback must still use the original measure.
            let shift = if !list && shaped.label.is_none() && single {
                geo.display_shift
            } else {
                0
            };
            // In a list TeX reduces \displaywidth by the left margin.
            // Keep that inset even on an overfull row. The normal width
            // below still includes it, so put it back exactly once.
            let measure = full.checked_sub(side).ok_or(Error::Geometry)?;
            let room = eq
                .display_measure(measure, geo.display_margin.saturating_add(shift), dims[0].0)
                .checked_add(side)
                .ok_or(Error::Geometry)?;
            display_shift = room.saturating_sub(full.saturating_add(geo.display_margin));
            room
        } else if p.unbreakable_alignment()
            && let Content::Object(obj) = p.runs[0].content
        {
            super::equations::Equation::with_margin(
                u64::from(obj.width),
                full,
                geo.display_margin,
                dims[0].0,
            )
        } else {
            full
        }
    } else {
        full
    };
    let text_width = full
        .checked_sub(side.checked_add(right).ok_or(Error::Geometry)?)
        .and_then(|w| w.checked_sub(marker.map_or(0, |m| m.inset)))
        .filter(|w| *w > 0)
        .ok_or_else(|| {
            Error::Furniture(format!("paragraph {}: no room for list text", index + 1))
        })?;
    let indent = if let Some(indent) = p.composition.indent {
        (f64::from(indent) * base / f64::from(geo.settings.size)).round() as u32
    } else if p.article_ink {
        (p.block.indent as f64 * (72. / 72.27) * base / f64::from(geo.settings.size)).round() as u32
    } else if geo.frame.is_some() {
        (p.block.indent as f64 * base / f64::from(geo.settings.size)).ceil() as u32
    } else {
        (p.block.indent as f64 / f64::from(geo.scale)).ceil() as u32
    };
    let hang = p
        .slide_format
        .map_or(continuation, |f| (f.hang / geo.scale).round() as u32)
        .min(side);
    let first_room = (text_width + hang)
        .checked_sub(indent)
        .ok_or(Error::Geometry)?;
    if let Some(eq) = &p.equation {
        *budget = budget
            .checked_sub(eq.len() - 1)
            .ok_or(typeset::Error::PieceLimit)?;
        let single = p.tagged_equation();
        let gap = if single {
            let size = p.runs[0].size.unwrap_or(geo.settings.size);
            (dims[0].0 * f64::from(super::ams_align::quad(size))).ceil() as u64
        } else {
            base as u64
        };
        let reserve = shaped.label.as_ref().map_or(0, |(_, w)| *w + gap);
        let Content::Object(whole) = p.runs[0].content else {
            return Err(Error::Geometry);
        };
        let advance = (f64::from(whole.width) * dims[0].0 / 1000.).ceil() as u64;
        if advance > u64::from(first_room).saturating_sub(reserve) {
            let elastic = p.elastic_display(geo.display_margin);
            let compact = if elastic {
                eq.fit_binary_glue(first_room, reserve, dims[0].0)
            } else {
                None
            };
            // In an AMS equation the number may move away. Only split
            // the formula itself if it still exceeds the entire column.
            let layout = match compact {
                Some(row) => Some(row),
                None if single && advance <= u64::from(first_room) => None,
                None if single => Some(match eq.fit_binary_glue(first_room, 0, dims[0].0) {
                    Some(row) => row,
                    None => eq.layout(first_room, 0, dims[0].0, index, elastic)?,
                }),
                None => Some(eq.layout(first_room, reserve, dims[0].0, index, elastic)?),
            };
            if let Some(layout) = layout {
                // Shrinking only the horizontal glue preserves both fine
                // edges. A real wrap instead supplies a new outer box.
                let envelope = layout.envelope;
                if layout.rows.len() != 1 || (envelope.up, envelope.down) != (whole.up, whole.down)
                {
                    let size = f64::from(p.runs[0].size.unwrap_or(geo.settings.size));
                    (dims[0].1, dims[0].2) = vertical_extent(
                        p,
                        f64::from(envelope.up) * size,
                        f64::from(envelope.down) * size,
                    );
                }
                shaped.wrapped = Some(Box::new(layout));
            }
        }
    }
    let mut k = 0;
    let mut pieces = typeset::measure(
        &p.text,
        index,
        if p.english.is_some() || p.composition.enabled && !p.display_math && p.slide.is_none() {
            u32::MAX
        } else {
            text_width
        },
        *budget,
        !p.slide_format.is_some_and(|f| f.label.is_some()),
        &mut |i, start, text| {
            let first = shaped.glyphs.items.len();
            let mut at = start;
            let end = start + text.len();
            while at < end {
                while p.runs.get(k + 1).is_some_and(|next| next.start <= at) {
                    k += 1;
                }
                let stop = p.runs.get(k + 1).map_or(end, |r| r.start.min(end));
                let mut run = p.runs[k];
                if let Some(layout) = &shaped.wrapped {
                    run.content = Content::Object(layout.envelope);
                }
                let first_in_run = shaped.glyphs.items.len();
                if matches!(run.content, Content::Text)
                    && (p.slide_format.is_some_and(|f| f.label.is_some())
                        || run.size.is_some() && label::subscript(&p.text[at..stop]))
                {
                    label::append_label(
                        &mut shaped.glyphs,
                        &p.text,
                        at..stop,
                        &shapers[run.face],
                        dims[k].0,
                        run.size.ok_or(Error::Geometry)?,
                        p.composition.tag_script.map(|s| s.base),
                    )?;
                } else {
                    shaped.append(run, &mut shapers[run.face], i, at..stop, &p.text, dims[k].0)?;
                }
                if (p.composition.enabled || p.article_ink)
                    && matches!(run.content, Content::Text)
                    && (!p.composition.xe
                        || p.slide_format.is_some_and(|s| s.symbol_advance.is_some())
                            && p.text[at..stop].starts_with(['▶', '•']))
                {
                    super::latin::advances(p, &mut shaped.glyphs, first_in_run, &run, dims[k].0)?;
                }
                if let Some(marks) = &p.marks {
                    for glyph in &mut shaped.glyphs.items[first_in_run..] {
                        glyph.y_offset += marks.raise(&p.text, glyph.text_range.start);
                    }
                }
                shaped.owners.resize(shaped.glyphs.items.len(), k);
                at = stop;
            }
            let g = &mut shaped.glyphs;
            let width = usize::try_from(g.position(g.items.len()) - g.position(first))
                .map_err(|_| Error::Overflow)?;
            Ok::<_, Error>(spacing::measure(g, &p.text, first, width, |a, b, math| {
                if p.slide_format.is_some_and(|s| s.label.is_some()) {
                    return 0;
                }
                let left = dims[shaped.owners[a]].0;
                let right = dims[shaped.owners[b]].0;
                if math {
                    if let Content::Glue(_) = p.runs[shaped.owners[b]].content {
                        return 0;
                    }
                    match p.spacing.quarter {
                        QuarterEm::Body => left,
                        QuarterEm::Math => right,
                        QuarterEm::Base => base,
                    }
                } else if left != right && p.spacing.separate_sizes {
                    0.
                } else {
                    left.min(right)
                }
                .round() as u32
            }))
        },
    )?;
    // \@hangfrom keeps the first line at full measure. Measure the
    // number and quad after shaping so a wrapped title aligns under
    // its first word, even for a multi-level or appendix number.
    let (text_width, hang) = if area.is_none()
        && let Some(at) = p.heading_label_end()
        && let Some(end) = shaped.glyphs.boundary(at)
        && let Ok(prefix) = u32::try_from(shaped.glyphs.position(end))
        && prefix < text_width
    {
        (text_width - prefix, hang + prefix)
    } else {
        (text_width, hang)
    };
    // listings sets its line number in the left margin. Give that
    // measured prefix more room only on the first physical line, and
    // keep it on the sheet even for an unusually narrow margin.
    let gutter = if let Some(gap) = p.composition.number_gap
        && area.is_none()
        && let Some(glue) = p
            .runs
            .iter()
            .find(|run| matches!(run.content, Content::Glue(_)))
        && let Some(end) = shaped.glyphs.boundary(glue.start)
    {
        let width = shaped.glyphs.position(end) as f32 + gap / geo.scale;
        let margin = (geo.settings.margin_x / geo.scale).max(0.) + (side + indent) as f32;
        width.min(margin).round() as u32
    } else {
        0
    };
    let first_room = first_room.checked_add(gutter).ok_or(Error::Geometry)?;
    if (p.composition.enabled || p.composition.column_width().is_some())
        && !p.display_math
        && p.slide.is_none()
    {
        super::japanese::horizontal::emergency(
            p,
            &shaped.glyphs,
            &mut pieces,
            index,
            first_room,
            text_width,
            *budget,
        )?;
    }
    *budget -= pieces.len();
    // Object replacement characters offer breaks on both sides. The
    // glue before an inline operator is elastic but never a legal cut.
    if !p.slots.is_empty() || !shaped.frames.is_empty() || p.inline_cuts.iter().any(|s| s.joined) {
        super::glue::join(&mut pieces, |end| {
            // A live page number is a digit sequence. U+FFFC alone
            // would allow a break between the period and digits in p.23.
            let page = !p.slots.is_empty()
                && p.text[..end].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '.')
                && p.slots
                    .binary_search_by_key(&end, |slot| p.runs[slot.run].start)
                    .is_ok_and(|i| {
                        matches!(
                            p.slots[i].kind,
                            super::ReservationKind::Page {
                                trailing: false,
                                ..
                            }
                        )
                    });
            page || shaped
                .frames
                .iter()
                .any(|f| f.bytes.start < end && end < f.bytes.end)
                || p.inline_cuts
                    .binary_search_by_key(&end, |s| s.byte)
                    .is_ok_and(|i| p.inline_cuts[i].joined)
        });
    }
    let g = &mut shaped.glyphs;
    for (n, &(byte, color)) in p.colors.iter().enumerate() {
        let slot = g.boundary(byte).ok_or(Error::InsideCluster {
            index: n,
            paragraph: index,
            byte,
        })?;
        shaped.colors.push((slot, color));
    }
    for (n, (range, target)) in p.references.iter().enumerate() {
        let boundary = |byte| {
            g.boundary(byte).ok_or(Error::InsideCluster {
                index: n,
                paragraph: index,
                byte,
            })
        };
        shaped.links.push(Link {
            glyphs: boundary(range.start)?..boundary(range.end)?,
            target: target.clone(),
            trailing: 0,
        });
    }
    let first = first_room;
    if p.english.is_none()
        && let Some(piece) = pieces.first()
    {
        let used = piece.end_column - piece.start_column;
        if used > u64::from(first) {
            return Err(typeset::Error::TooWide {
                paragraph: index,
                source: 0..piece.visible,
                columns: used as usize,
            }
            .into());
        }
    }
    let em = |i: usize| dims[shaped.owners[i]].0;
    let measured;
    let p = if p.text_boxes.is_empty() {
        p
    } else {
        measured = super::text_box::place(p, g, &mut pieces, em, geo.scale, text_width)?;
        &measured
    };
    // Justified AMS paragraphs share the TeX glue and line fitness
    // calculation with jsclasses. Title lines, author lists and ragged
    // paragraph columns have stretchable side skips. They still need
    // the legal breaks inside a long inline formula.
    let tex_lines = geo.breaks.lines == super::book::BreakAlgorithm::Tex
        && p.slide.is_none()
        && (p.block.align == Alignment::Justify
            || p.article_ink && p.composition.paragraph_column()
            || p.article_title
            || p.article_skip == super::ArticleSkip::Author)
        && (!p.article_ink || p.english.is_some());
    #[cfg(feature = "layout-trace")]
    if p.article_ink && super::layout_trace::enabled() {
        super::layout_trace::record(serde_json::json!({
            "kind": "paragraph", "id": index, "title": p.article_title,
            "role": format!("{:?}", p.article_skip), "bytes": p.text.len(),
            "first": first as f32 * geo.scale, "width": text_width as f32 * geo.scale,
        }));
    }
    let mut adjustments = Vec::new();
    let division_limit = division_limit(p, geo);
    // amsart reserves \captionindent on both sides except on a single centered
    // line. Its TeX search temporarily returns both margins to the final
    // line. Keep the original measure for the single-line result.
    let caption_side = if let Some(style) = p.article_skip.captions() {
        let side = (style.indent as f32 * 0.001 * 72. / 72.27 / geo.scale).round() as u32;
        if side.saturating_mul(2) < text_width.min(first) {
            side
        } else {
            0
        }
    } else {
        0
    };
    let caption_margin = 2 * caption_side;
    let tex_dash =
        (tex_lines || super::japanese::horizontal::js_prose(p)) && p.text.contains(['–', '—']);
    if tex_dash {
        super::glue::join(&mut pieces, |end| super::latin::before_dash(p, end));
    }
    if geo.breaks.line_settings.explicit_hyphen == 10_000 || division_limit == 0 {
        super::glue::join(&mut pieces, |end| {
            continues_word(&p.text, end) || tex_dash && super::latin::after_dash(p, end)
        });
    }
    let mut reader_offsets = Vec::new();
    let reader = super::reader::compose(p, g, full, base as u64, em, &pieces, &mut reader_offsets);
    let horizontal = if reader.is_some() {
        reader
    } else if (area.is_none() || p.slide_format.is_some())
        && (marker.is_none() || tex_lines && p.article_list.is_some())
        && !p.display_math
        && (p.composition.enabled || tex_lines)
    {
        // Resolve every source boundary on the original clusters first.
        // Only the paragraph search sees conditional ligature fragments.
        let opened = if tex_lines
            && p.article_ink
            && division_limit > 0
            && geo.breaks.line_settings.hyphen < 10_000
        {
            super::latin::ligatures::open(
                p,
                &mut shaped,
                shapers,
                geo.breaks.line_settings.hyphen_patterns,
                |k| dims[k].0,
            )
        } else {
            Vec::new()
        };
        // Glyph placement and clipping require integer units. Preserve the
        // fractional measure for TeX's line costs, including the separately
        // rounded first-line indent and the margins of a hanging paragraph.
        // The AMS abstract also sets fractional margins (3pc per side).
        let use_precise_measure = p.composition.enabled || p.article_summary;
        let correction = if use_precise_measure && area.is_none() && !p.composition.natural_column()
        {
            let units = base / f64::from(geo.settings.size);
            let measure = p
                .composition
                .column_width()
                .map_or(geo.measure, |w| geo.measure.min(f64::from(w)));
            let error = |length: f32| {
                let u = f64::from(length) * units;
                u.round() - u
            };
            let side = error(p.composition.side.unwrap_or(p.side_inset as f32));
            let room = measure * units - f64::from(full)
                + if p.composition.left_only {
                    side
                } else {
                    2. * side
                };
            let first = room + p.composition.indent.map_or(0., error)
                - if p.composition.hanging { side } else { 0. };
            [first, room]
        } else {
            [p.slide_width_correction(text_width - caption_margin, geo.scale); 2]
        };
        let inline_margin = geo.inline_margin.filter(|_| {
            !p.display_math
                && area.is_none()
                && p.slide.is_none()
                && side == 0
                && right == 0
                && caption_margin == 0
                && marker.is_none()
                && shaped.frames.is_empty()
                && shaped.label.is_none()
                && p.callouts.is_empty()
                && p.multicol.is_none()
                && p.composition.full_display()
        });
        let layout = super::japanese::horizontal::layout(
            p,
            shapers,
            &mut shaped.glyphs,
            &shaped.owners,
            &mut shaped.links,
            &mut shaped.hyphens,
            &opened,
            |i| dims[shaped.owners[i]].0,
            &pieces,
            first - caption_margin,
            text_width - caption_margin,
            correction,
            caption_margin,
            inline_margin,
            geo.scale,
            f64::from(geo.settings.size) / base,
            p.composition
                .local_emergency_em
                .unwrap_or(geo.breaks.emergency_stretch)
                * geo.settings.size
                * if p.article_ink { 72. / 72.27 } else { 1. },
            geo.breaks.line_settings,
            geo.breaks.microtype,
            division_limit,
            &mut adjustments,
        );
        super::latin::ligatures::close(&mut shaped, opened, layout.is_some());
        layout
    } else {
        None
    };
    let g = &mut shaped.glyphs;
    let em = |i: usize| dims[shaped.owners[i]].0;
    let (first, text_width) = if caption_side > 0
        && horizontal.as_ref().map_or_else(
            || g.position(g.items.len()) > u64::from(text_width) || p.text.contains('\n'),
            |para| para.lines.len() > 1,
        ) {
        right += caption_side;
        (first - caption_margin, text_width - caption_margin)
    } else {
        (first, text_width)
    };
    if horizontal.is_none() && p.article_ink && !p.inline_cuts.is_empty() {
        super::glue::english::fixed_formula_spaces(p, g, &mut pieces, em)?;
    }
    let mut slots = if p.glues.is_empty() || horizontal.is_some() {
        vec![]
    } else {
        super::glue::slots(p, g, em, &mut pieces)?
    };
    let english = if p.english.is_some() && horizontal.is_none() {
        Some(super::glue::english::EnglishLines::new(
            p,
            g,
            &shaped.owners,
            shapers,
            em,
            base,
            geo.breaks,
            division_limit,
            &mut pieces,
            &mut slots,
            budget,
        )?)
    } else {
        None
    };
    let body_ink = area.as_ref().is_some_and(|a| a.body_ink()) && geo.frame.is_some();
    let title_ascent = area.as_ref().map_or(0, |a| a.title_ascent());
    let fill_pad = (300. * p.composition.colorbox_em()).round() as u64;
    let pad = (340. * p.composition.frame_unit(geo.settings.size)).round() as u64;
    let mut height = |g: &Glyphs, a: usize, b: usize, first: bool| {
        let (mut up, mut down) = match geo.frame.map(|f| f.ascent) {
            // A custom pitch uses the runs' own cells, including small type.
            Some(_) if p.line_pitch.is_some() || p.article_ink => (0, 0),
            Some(ascent) => {
                let (u, d) = cell(geo.settings.size, ascent);
                (u.ceil() as u64, d.ceil() as u64)
            }
            None => (
                (geo.ascent * 1000.).ceil() as u64,
                (geo.descent * 1000.).ceil() as u64,
            ),
        };
        if first && let Some(mark) = marker {
            for glyph in &mark.glyphs {
                let (u, d) = shapers[mark.face].ink(glyph, mark.size);
                up = up.max(u);
                down = down.max(d);
            }
        }
        for (&owner, glyph) in shaped.owners[a..b].iter().zip(&g.items[a..b]) {
            let run = p.runs[owner];
            let (mut rise, mut fall) = (0, 0);
            // The depth below the last baseline affects frame centering.
            // A line without descenders should not reserve a full cell.
            if !(body_ink && matches!(run.content, Content::Text)) {
                rise = dims[owner].1;
                fall = dims[owner].2;
            }
            if geo.frame.is_some()
                && matches!(run.content, Content::Text)
                && (!p.composition.enabled || p.composition.ink_metrics || run.face >= 2)
            {
                let size = run.size.unwrap_or(geo.settings.size);
                let text = &p.text[glyph.text_range.clone()];
                let tex = if let Some(mode) = p.article_japanese
                    && run.face < 2
                    && super::japanese::horizontal::ideographic(text)
                {
                    let (a, d) = match mode {
                        super::book::ArticleJapanese::Uptex => cell(size, 880),
                        super::book::ArticleJapanese::Ptex => {
                            let em = 1000. * f64::from(size) / 0.962216;
                            (0.777588 * em, 0.138855 * em)
                        }
                    };
                    Some((a.round() as u64, d.round() as u64))
                } else if !p.composition.xe
                    && p.slide_format.as_ref().is_some_and(|s| s.themed())
                    && text
                        .chars()
                        .any(|c| matches!(c,'\u{3000}'..='\u{9fff}' | '\u{ff00}'..='\u{ffef}'))
                {
                    // LuaTeX-ja's JFM applies to the Japanese runs on
                    // this line. A local size affects its own line only.
                    let (a, d) = cell(size, 880);
                    Some((a.round() as u64, d.round() as u64))
                } else if (p.composition.enabled || p.article_ink) && !p.composition.xe {
                    super::latin::dimensions(p, run.face, size, text)
                } else {
                    None
                };
                let (u, d) = tex.unwrap_or_else(|| shapers[run.face].ink(glyph, size));
                rise = rise.max(u);
                fall = fall.max(d);
            }
            // Inner boxes close first. Enclosing boxes include their rules.
            for frame in &mut shaped.frames {
                if frame.bytes.contains(&glyph.text_range.start) {
                    if frame.fill == Some(true) && !matches!(run.content, Content::Glue(_)) {
                        let size = run.size.unwrap_or(geo.settings.size);
                        rise = rise.max((840. * size).round() as u64);
                        fall = fall.max((360. * size).round() as u64);
                    }
                    let padding = if frame.fill.is_some() { fill_pad } else { pad };
                    rise += padding;
                    fall += padding;
                    frame.up = frame.up.max(rise);
                    frame.down = frame.down.max(fall);
                }
            }
            up = up.max(rise);
            down = down.max(fall);
        }
        if first {
            up = up.max(title_ascent).max(u64::from(p.first_ascent)) + u64::from(p.top_space);
        }
        if !p.callouts.is_empty() {
            super::callout::height(p, first, b == g.items.len(), &mut up, &mut down);
        }
        (up, down)
    };
    let inset = |i| {
        if i == 0 {
            full - text_width - hang + indent
        } else {
            full - text_width
        }
    };
    let (planned, bands) = if let Some(area) = area.as_ref().filter(|a| a.variable()) {
        let reserve = shaped.label.as_ref().map_or(0, |(_, w)| *w + base as u64);
        let (para, bands) = area.wrap(
            &pieces,
            inset,
            |a, b, first| {
                let lo = g.boundary(a).ok_or(Error::Geometry)?;
                let hi = g.boundary(b).ok_or(Error::Geometry)?;
                Ok(height(g, lo, hi, first))
            },
            |i, j| {
                if let Some(plan) = &english {
                    let (width, mark) = plan.minimum(&pieces, i, j);
                    return (reserve + width, mark);
                }
                let start = if i == 0 { 0 } else { pieces[i - 1].end };
                let width = pieces[j - 1].end_column - pieces[i].start_column
                    + super::glue::minimum(&slots, start, pieces[j - 1].end);
                (reserve + width, 0)
            },
        )?;
        (Some(para), bands)
    } else {
        (None, Vec::new())
    };
    let available = |i: usize| {
        if i == 0 && gutter > 0 {
            first_room
        } else {
            bands.get(i).map_or(full, |b| b.units) - inset(i)
        }
    };
    let para = if let Some(para) = horizontal {
        para
    } else if let Some(plan) = english {
        plan.layout(
            p,
            index,
            g,
            em,
            &pieces,
            available,
            &slots,
            planned,
            &mut shaped.hyphens,
        )?
    } else if slots.is_empty() {
        let para = match planned {
            Some(para) => para,
            None => typeset::wrap(&pieces, text_width, first)?,
        };
        spacing::align(
            g,
            &p.text,
            &para,
            |i| (p.block.align == Alignment::Justify).then(|| available(i)),
            em,
        )?;
        para
    } else {
        super::glue::layout(p, index, g, em, &pieces, available, &slots, planned)?
    };
    // Reflow associates each edited byte position with its actual line
    // at the current scale. A skip at a break belongs to the preceding
    // line. It has no width and must not affect line-breaking choices.
    let mut skips = p
        .slide_skips
        .iter()
        .filter(|_| p.slide.is_some())
        .peekable();
    let mut skipped = 0u64;
    let mut line_gaps = p.line_gaps.iter().peekable();
    for (line_no, line) in para.lines.iter().enumerate() {
        // Only change the step into the following row. The first row
        // of a new page uses its own top skip instead.
        let mut gap = 0i32;
        while let Some(&(_, n)) = line_gaps.next_if(|&&(byte, _)| byte <= line.source.start) {
            gap = gap.saturating_add(n);
        }
        let entry = reader_offsets.get(line_no);
        let room = if entry.is_some() {
            full
        } else {
            available(line_no)
        };
        let mut slack = (room - line.columns) as f32;
        if slack > 0.
            && p.slide_format.is_some()
            && matches!(p.block.align, Alignment::Center | Alignment::Right)
        {
            slack = (slack + p.slide_width_correction(room, geo.scale) as f32).max(0.);
        }
        let inset = (inset(line_no) - right) as f32 - if line_no == 0 { gutter as f32 } else { 0. }
            + if p.tagged_equation() {
                slack / 2.
            } else if shaped.wrapped.is_some() {
                0.
            } else if let Some((last, _)) = p.multline.last() {
                let tagged = if p.article_ink && p.left_label {
                    &p.multline[0].0
                } else {
                    last
                };
                let used = (f64::from(tagged.width) * dims[0].0 / 1000.).ceil() as u64;
                let gap = if p.article_ink {
                    (10. * (72. / 72.27) / geo.scale).ceil() as u64
                } else {
                    base as u64
                };
                if let Some((_, label)) = &shaped.label
                    && used + label + gap > u64::from(room)
                {
                    return Err(Error::Furniture(format!(
                        "paragraph {}: no room for display label and gap",
                        index + 1
                    )));
                }
                0.
            } else if p.ams_fields().is_some() {
                // The other rows share this axis. Place the tags once
                // the widths and occupied fields of every row are known.
                slack / 2.
            } else if let Some((_, label)) = &shaped.label {
                // BoxPlacement.numbered_inset, in basic font units.
                let remaining = u64::from(room - line.columns)
                    .checked_sub(*label + base as u64)
                    .ok_or_else(|| {
                        Error::Furniture(format!(
                            "paragraph {}: no room for display label and one em gap",
                            index + 1
                        ))
                    })?;
                let start = (slack / 2.).min(remaining as f32);
                if p.left_label { slack - start } else { start }
            } else {
                match p.block.align {
                    Alignment::Justify
                        if (p.composition.plain_caption() || p.article_skip.caption())
                            && para.lines.len() == 1 =>
                    {
                        slack / 2.
                    }
                    Alignment::Justify | Alignment::Left => 0.,
                    Alignment::Center => slack / 2.,
                    Alignment::Right => slack,
                }
            };
        let (left, expansion) = adjustments.get(line_no).copied().unwrap_or_default();
        // Line advances are nonnegative. The natural start of a
        // protruding item label belongs before the first glyph, while
        // the wrapping calculation already used its signed glue.
        let hang = if line_no == 0 {
            p.composition
                .label_overhang
                .map_or(0., |(_, excess)| excess as f32)
        } else {
            0.
        };
        let inset = inset - left - hang - display_shift as f32;
        // The break search already kept the exact first-line measure.
        // Use the corresponding indent when placing the selected line.
        let inset = if line_no == 0 && !g.residual.is_empty() && p.block.align == Alignment::Justify
        {
            inset
                + p.composition
                    .indent
                    .map_or(0., |v| v / geo.scale - indent as f32)
        } else {
            inset
        };
        let inset = entry.map_or(inset, |e| e.inset);
        if line_no == 0 {
            shaped.edges[0] = inset / base as f32;
        }
        shaped.edges[1] = (inset + line.columns as f32) / base as f32;
        let a = g.boundary(line.source.start).ok_or(Error::Geometry)?;
        let b = g.boundary(line.visible_end).ok_or(Error::Geometry)?;
        let (up, down) = height(g, a, b, line_no == 0);
        let band = area
            .as_mut()
            .map(|flow| {
                flow.line_extent(inset, line.columns, line_no == 0);
                flow.put(up, down, line_no == 0, bands.get(line_no).copied(), full)
            })
            .transpose()?;
        let baseline = band.map_or(0, |b| b.baseline) + skipped;
        let mut below = 0u64;
        while let Some(&(_, gap)) = skips.next_if(|&&(at, _)| at <= line.source.end) {
            below += u64::from(gap);
        }
        skipped += below;
        // Carry the chosen line break across both page searches. A
        // synthetic hyphen has no source bytes. TeX also marks a break
        // after the final hyphen of a dash ligature as discretionary.
        let divided_word = line_no > 0
            && p.slide.is_none()
            && (shaped.hyphens.binary_search_by_key(&a, |h| h.0).is_ok()
                || continues_word(&p.text, line.source.start)
                || tex_dash && super::latin::after_dash(p, line.source.start));
        let broken_penalty = if divided_word {
            geo.breaks.broken_penalty
        } else {
            0
        };
        rows.push(Row {
            table: None,
            paragraph: index,
            glyphs: a..b,
            up,
            down,
            baseline,
            area: band.map(|b| (b.left, b.units)),
            // Lists and the AMS abstract keep their local baseline
            // distance at the start of each paragraph and display.
            pitch: if entry.is_some() {
                let step = (geo.settings.leading * 0.85).max(geo.settings.size * 1.35);
                NonZeroU32::new((step * 1000.).round() as u32)
            } else if gap < 0 {
                // Negative skips reduce the nominal step. Preserve the
                // minimum clearance of the two actual ink boxes.
                let pitch = p.line_pitch.map_or_else(
                    || (geo.settings.leading * 1000.).round() as u32,
                    NonZeroU32::get,
                );
                NonZeroU32::new(pitch.saturating_add_signed(gap).max(1))
            } else if line_no > 0 || p.composition.local_first_pitch() || p.article_summary {
                p.line_pitch
            } else {
                None
            },
            before: if line_no == 0 {
                area.as_ref().map_or_else(
                    || p.composition.plain_skip(1000 * u64::from(p.block.before)),
                    |a| a.pending_skip(),
                )
            } else {
                gap.max(0) as u64 + entry.map_or(0, |e| u64::from(e.gap))
            },
            inset,
            expansion,
            right: false,
            // Bind only the two lines of the broken word. A manual
            // page break opens a paragraph and never reaches this case.
            locked: line_no > 0
                && (entry.is_some_and(|e| e.lock) || p.keep_whole || broken_penalty >= 10_000),
            top_float: false,
            top_padding: None,
            exact_gap: false,
            short_display: false,
            replaces_below_display: false,
            divided_word,
            page_penalty: broken_penalty,
            note_rule: (0, 0),
            // Only a skip after the last line remains to be added to
            // the frame cursor. Others are part of the baseline deltas.
            extra: if line_no + 1 == para.lines.len() {
                below
            } else {
                0
            },
        });
    }
    let count = u32::try_from(para.lines.len())
        .ok()
        .and_then(NonZeroU32::new)
        .ok_or(Error::Overflow)?;
    Ok((shaped, count))
}
