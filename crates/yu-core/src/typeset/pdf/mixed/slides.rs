//! One explicit frame per logical page. Flow and fixed panels have independent
//! cursors. All exclusions are known before breaking the first body line,
//! even if the corresponding panel occurs late in the source.
mod background;
pub(super) use background::Stripe;
mod tex;
use super::{
    Error, Geometry, Paragraph, Row,
    book::{Book, PageStyle},
    typeset,
};
use std::{num::NonZeroU32, ops::Range};
pub(super) use tex::Cell;
pub use tex::SlideFonts;
pub(super) use tex::{Format, append_label, fit, fit_labels, paint};
mod continuation;
mod folio;
pub(super) use continuation::Breaks;
pub(super) use folio::Counter;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Panel {
    pub id: usize,
    pub x: u32,
    pub y: u32,
    pub width: u32,
    pub height: u32,
    pub wrap: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Slide {
    /// Zero-based logical slide. All steps share one layout.
    pub page: usize,
    /// First step on which this paragraph is visible, starting at zero.
    pub step: usize,
    pub title: bool,
    pub panel: Option<Panel>,
}

/// Physical output pages of each logical slide, in order. A manuscript
/// without slides or with inconsistent slide boundaries has no such map.
pub fn slide_pages(paragraphs: &[Paragraph]) -> Vec<Range<usize>> {
    let mut pages = vec![];
    for p in paragraphs {
        let Some(slide) = p.slide.as_deref() else {
            return vec![];
        };
        if append(&mut pages, slide).is_err() {
            return vec![];
        }
    }
    pages
}

// A step begins at a paragraph. Count these boundaries instead of using
// an unchecked user-supplied index as an allocation size.
fn append(pages: &mut Vec<Range<usize>>, slide: &Slide) -> Result<(), Error> {
    if slide.page == pages.len() {
        let first = pages.last().map_or(0, |r| r.end);
        pages.push(first..first);
    } else if pages.len().checked_sub(1) != Some(slide.page) {
        return Err(error(pages.len(), "invalid page order"));
    }
    let range = pages.last_mut().unwrap();
    if slide.step == range.len() {
        range.end += 1;
    } else if range.len().checked_sub(1) != Some(slide.step) {
        return Err(error(slide.page, "invalid step order"));
    }
    Ok(())
}

// Adjacent vertical skips collapse to the larger value. Author-specified
// minima never participate in the class's display shrinkage.
#[derive(Clone, Copy, Default)]
struct Skip {
    minimum: u64,
    natural: u64,
}

impl Skip {
    fn fixed(n: u64) -> Self {
        Self {
            minimum: n,
            natural: n,
        }
    }

    fn merge(self, other: Self) -> Self {
        Self {
            minimum: self.minimum.max(other.minimum),
            natural: self.natural.max(other.natural),
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Cursor {
    last: Option<(u64, u64)>,
    title: bool,
    end: Option<f32>,
    after: Skip,
}

struct Frame {
    counter: Option<Counter>,
    number: usize,
    total: usize,
    center: bool,
    has_title: bool,
    continuations: usize,
}

pub(super) struct Flow {
    frames: Vec<Frame>,
    paper_height: f32,
    title_width: u32,
    masks: Vec<Vec<Panel>>,
    pub counts: Vec<u32>,
    pub pages: Vec<Range<usize>>,
    body: Cursor,
    panel: Cursor,
    current: Option<Slide>,
    gap: u64,
    leading: u64,
    margin: u32,
    top: u64,
    bottom: u64,
    width: u32,
}

fn error(page: usize, msg: &str) -> Error {
    Error::Furniture(format!("slide {}: {msg}", page + 1))
}

impl Flow {
    pub fn new(paragraphs: &[Paragraph], book: &Book, gap: f32) -> Result<Option<Self>, Error> {
        if !paragraphs.iter().any(|p| p.slide.is_some()) {
            return Ok(None);
        }
        let s = &book.settings;
        // Only the origin and measure participate in integer panel arithmetic.
        // A physical sheet may leave a fractional remainder on the right.
        if book.columns.is_some() || s.margin_x.fract() != 0. || book.width().fract() != 0. {
            return Err(error(0, "expected a single fixed-width slide frame"));
        }
        let mut frames = Vec::new();
        let mut masks: Vec<Vec<Panel>> = Vec::new();
        let mut pages = Vec::new();
        let mut previous = None;
        for p in paragraphs {
            let slide = p.slide.as_deref().ok_or_else(|| {
                error(
                    masks.len().saturating_sub(1),
                    "content outside a slide or unsupported footnote",
                )
            })?;
            append(&mut pages, slide)?;
            if slide.page == masks.len() {
                masks.push(vec![]);
                frames.push(Frame {
                    counter: None,
                    number: 0,
                    total: 0,
                    center: book.style == PageStyle::Beamer,
                    has_title: false,
                    continuations: 0,
                });
                previous = None;
            }
            let frame = &mut frames[slide.page];
            // The measured stack already distributed the frame's glue.
            // A cover or untitled frame has no title panel to signal this.
            if p.slide_format.is_some_and(|s| s.themed()) {
                frame.center = false;
            }
            if let Some(counter) = p.slide_counter {
                frame.counter = Some(counter);
            }
            if p.slide_format.is_some_and(|s| s.heading.is_some()) {
                frame.continuations = frame.continuations.max(1);
            }
            if let Some(breaks) = &p.slide_breaks {
                frame.center = false;
                if let Some(&(last, _)) = breaks.lines.last() {
                    frame.continuations = frame.continuations.max(last + 1);
                }
            }
            frame.has_title |= slide.title && p.byte_len() > 0;
            if let Some(panel) = slide.panel {
                // The text has already flowed around absolute coordinates.
                // Translating it afterwards could put it inside a panel.
                frame.center = false;
                if panel.width == 0
                    || panel.height == 0
                    || panel.x as f64 + panel.width as f64 > f64::from(s.width)
                    || panel.y as f64 + panel.height as f64 > f64::from(s.height)
                {
                    return Err(error(slide.page, "placed rectangle outside the page"));
                }
                if panel.wrap && Some(panel.id) != previous {
                    masks[slide.page].push(panel);
                }
                previous = Some(panel.id);
            } else {
                previous = None;
            }
        }
        let mut cursor = 0;
        for (i, (frame, range)) in frames.iter().zip(&mut pages).enumerate() {
            if frame.continuations > 0 && range.len() > 1 {
                return Err(error(i, "pause and frame breaks cannot share a slide"));
            }
            *range = cursor..cursor + range.len().max(frame.continuations);
            cursor = range.end;
        }
        folio::assign(&mut frames);
        for page in &mut masks {
            page.sort_by_key(|r| r.x);
        }
        Ok(Some(Self {
            frames,
            paper_height: s.height,
            title_width: (s.width - 2. * TITLE_INSET).floor() as u32,
            counts: vec![0; masks.len()],
            pages,
            masks,
            body: Cursor::default(),
            panel: Cursor::default(),
            current: None,
            gap: (gap * 1000.).ceil() as u64,
            leading: (s.leading * 1000.).ceil() as u64,
            margin: s.margin_x as u32,
            top: (s.margin_y * 1000.).ceil() as u64,
            bottom: ((s.height - book.bottom) * 1000.).floor() as u64,
            width: book.width() as u32,
        }))
    }

    /// Center the logical frame once, before its overlays are expanded.
    /// All distances are in thousandths of a PDF point. The default Beamer
    /// theme uses 1fil above the body and 1.5fil below it.
    pub fn align(&self, rows: &mut [Row], paragraphs: &[Paragraph]) {
        let mut start = 0;
        for (frame, &count) in self.frames.iter().zip(&self.counts) {
            let end = start + count as usize;
            let lines = &mut rows[start..end];
            start = end;
            if tex::stock::position(lines, paragraphs, self.paper_height) {
                continue;
            }
            if !frame.center {
                tex::position(lines, paragraphs);
                continue;
            }
            let split = lines.partition_point(|r| {
                paragraphs[r.paragraph]
                    .slide
                    .as_ref()
                    .is_some_and(|s| s.title)
            });
            let (title, body) = lines.split_at_mut(split);
            let Some(first) = body.first() else { continue };
            let title_height = if frame.has_title {
                title.last().map_or(0, |r| r.baseline + r.down)
            } else {
                0
            };
            let lead = paragraphs[first.paragraph]
                .line_pitch
                .map_or(self.leading, |p| u64::from(p.get()));
            let lead = tex_pitch(lead);
            let last = body.last().unwrap();
            let slack = self.bottom.saturating_sub(last.baseline + last.down);
            let initial = (title_height + lead)
                .saturating_sub(first.baseline)
                .min(slack);
            // The first pass has reserved each minimum. Distribute the
            // remaining display skips before the outer infinite glue.
            let wanted: u64 = body.iter().map(|r| r.before).sum();
            let allowed = wanted.min(slack - initial);
            let delta = initial + (slack - initial - allowed) * 2 / 5;
            let mut cumulative = 0u64;
            for line in body {
                cumulative += line.before;
                let space = if allowed == wanted {
                    cumulative
                } else {
                    ((cumulative as u128 * allowed as u128) / wanted as u128) as u64
                };
                line.baseline += delta + space;
            }
        }
    }

    pub fn restart(&mut self) {
        self.current = None;
        self.counts.fill(0);
    }

    pub fn begin(
        &mut self,
        slide: Slide,
        scale: f32,
        before: u32,
        pitch: Option<NonZeroU32>,
        display: Option<f32>,
    ) -> Area<'_> {
        if self.current.is_none_or(|old| old.page != slide.page) {
            self.body = Cursor::default();
            self.panel = Cursor::default();
        }
        if self.current.and_then(|s| s.panel) != slide.panel {
            self.panel = Cursor::default();
        }
        let frame = &self.frames[slide.page];
        if frame.center && !frame.has_title && !slide.title && self.body.title {
            self.body = Cursor::default();
        }
        self.current = Some(slide);
        let (x, width, top, bottom, cursor, masks) = if let Some(panel) = slide.panel {
            (
                panel.x,
                panel.width,
                mpt(panel.y),
                mpt(panel.y + panel.height),
                &mut self.panel,
                &[][..],
            )
        } else {
            (
                self.margin,
                self.width,
                if frame.center && !slide.title {
                    0
                } else {
                    self.top
                },
                self.bottom,
                &mut self.body,
                &self.masks[slide.page][..],
            )
        };
        let title = frame.center && slide.title;
        // Small print may leave only a point between its cells. Reserve
        // that clearance even when a tall object increases the line height.
        let (leading, gap) = match pitch {
            Some(n) => (u64::from(n.get()), self.gap.min(1_000)),
            None => (self.leading, self.gap),
        };
        let after = std::mem::take(&mut cursor.after);
        let mut before = Skip::fixed(mpt(before)).merge(after);
        // With absolute panels, keep the fixed skips used to select bands
        // before a line is broken. Only unobstructed frames use short skips.
        if !frame.center
            && let Some(size) = display
        {
            before = before.merge(Skip::fixed(mpt((size * 0.9).round() as u32)));
            cursor.after = Skip::fixed(mpt((size * 0.7).round() as u32));
        }
        Area {
            center: frame.center,
            display,
            slide,
            x,
            width: if title { self.title_width } else { width },
            title,
            top: if title {
                (TITLE_INSET * 1000.).round() as u64
            } else {
                top
            },
            bottom,
            cursor,
            masks,
            scale,
            leading: if frame.center {
                tex_pitch(leading)
            } else {
                leading
            },
            gap,
            before,
            title_gap: if frame.center {
                0
            } else if pitch.is_some() {
                8000
            } else {
                10000
            },
            count: &mut self.counts[slide.page],
        }
    }
}

// Default frame title separation is 0.3 cm on all sides.
const TITLE_INSET: f32 = 3. * 72. / 25.4;

// Beamer leading is given in TeX points. Absolute coordinates are bp.
fn tex_pitch(milli: u64) -> u64 {
    (milli * 7200 + 3613) / 7227
}

fn mpt(x: u32) -> u64 {
    u64::from(x) * 1000
}

pub(super) struct Area<'a> {
    center: bool,
    display: Option<f32>,
    slide: Slide,
    title: bool,
    x: u32,
    width: u32,
    top: u64,
    bottom: u64,
    cursor: &'a mut Cursor,
    masks: &'a [Panel],
    scale: f32,
    leading: u64,
    gap: u64,
    before: Skip,
    title_gap: u64,
    count: &'a mut u32,
}

#[derive(Clone, Copy)]
pub(super) struct Band {
    pub left: f32,
    pub units: u32,
    pub baseline: u64,
}

impl Area<'_> {
    pub fn body_ink(&self) -> bool {
        self.center && !self.title
    }

    // Beamer's title starts with a LaTeX strut (.7 of the line pitch
    // above the baseline). Taller glyphs retain their natural height.
    pub fn title_ascent(&self) -> u64 {
        if self.title {
            (self.leading * 7 + 5) / 10
        } else {
            0
        }
    }

    /// Compare the last visible glyph of the preceding line plus two em
    /// with the left edge of the actual display. A pause is not a line.
    pub fn line_extent(&mut self, inset: f32, width: u32, first: bool) {
        if !self.center {
            return;
        }
        if first && let Some(size) = self.display {
            let short = !self.cursor.title
                && self
                    .cursor
                    .end
                    .is_some_and(|x| x + 2. * size <= inset * self.scale);
            // size10.clo and size11.clo, in thousandths of a point.
            let em = (1000. * size).round() as u64;
            let normal = Skip {
                minimum: 5000.min(em / 2),
                natural: em,
            };
            if !short && !self.cursor.title {
                self.before = self.before.merge(normal);
            }
            self.cursor.after = if short {
                let natural = if size == 11. { 6500 } else { em * 3 / 5 };
                Skip {
                    minimum: natural.saturating_sub(3000),
                    natural,
                }
            } else {
                normal
            };
        }
        self.cursor.end = Some((inset + width as f32) * self.scale);
    }

    // The frame is split only after all its lines have been shaped.
    // Fixed panels retain their original checked bounds.
    pub fn measure_frame(&mut self) {
        if self.slide.panel.is_none() && self.masks.is_empty() {
            self.bottom = u64::MAX;
        }
    }
    pub fn pending_skip(&self) -> u64 {
        self.before.natural - self.before.minimum
    }

    pub fn units(&self, geo: &Geometry<'_>) -> u32 {
        if self.slide.panel.is_none() && !self.title {
            geo.width.get()
        } else {
            self.convert(self.width)
        }
    }
    fn convert(&self, n: u32) -> u32 {
        (n as f64 / f64::from(self.scale) + 1e-5).floor() as u32
    }
    pub fn variable(&self) -> bool {
        !self.masks.is_empty()
    }

    fn advance(&self, cursor: Cursor, up: u64, first: bool) -> u64 {
        match cursor.last {
            None => self.top + up,
            Some((base, down)) => {
                let extra = if cursor.title && !self.slide.title {
                    self.title_gap
                } else {
                    0
                };
                base + (down + self.gap + up).max(self.leading)
                    + extra
                    + if first { self.before.minimum } else { 0 }
            }
        }
    }

    // Obstacles are sorted by x. Consume overlaps as a union and keep the
    // first widest opening. If the first unbreakable item cannot fit, try
    // the next bottom edge rather than drawing across an obstacle.
    fn band(&self, mut baseline: u64, up: u64, down: u64, need: u64) -> Option<Band> {
        while baseline.saturating_add(down) <= self.bottom {
            let mut at = self.x;
            let end = self.x + self.width;
            let mut best = (at, 0);
            let mut next = u64::MAX;
            for r in self.masks {
                let edge = mpt(r.y + r.height);
                if edge <= baseline - up
                    || mpt(r.y) >= baseline + down
                    || r.x >= end
                    || r.x + r.width <= self.x
                {
                    continue;
                }
                next = next.min(edge);
                let width = r.x.saturating_sub(at);
                if width > best.1 {
                    best = (at, width);
                }
                at = at.max(r.x + r.width);
            }
            if end.saturating_sub(at) > best.1 {
                best = (at, end - at);
            }
            let units = self.convert(best.1);
            if units > 0 && u64::from(units) >= need {
                return Some(Band {
                    left: best.0 as f32,
                    units,
                    baseline,
                });
            }
            if next == u64::MAX {
                break;
            }
            baseline = next.checked_add(up)?;
        }
        None
    }

    fn overflow(&self) -> Error {
        error(
            self.slide.page,
            if self.slide.panel.is_some() {
                "content exceeds placed rectangle"
            } else {
                "content exceeds slide frame"
            },
        )
    }

    pub fn put(
        &mut self,
        up: u64,
        down: u64,
        first: bool,
        band: Option<Band>,
        units: u32,
    ) -> Result<Band, Error> {
        let band = band.unwrap_or_else(|| Band {
            left: if self.title {
                TITLE_INSET
            } else {
                self.x as f32
            },
            units,
            baseline: self.advance(*self.cursor, up, first),
        });
        if band.baseline.saturating_add(down) > self.bottom {
            return Err(self.overflow());
        }
        self.cursor.last = Some((band.baseline, down));
        self.cursor.title = self.slide.title;
        *self.count += 1;
        Ok(band)
    }

    /// The available width depends on the height of the proposed line.
    /// Extend a trial only while its complete ink box fits. Keep the
    /// ordinary paragraph optimizer for all constant-width frames.
    pub fn wrap(
        &self,
        pieces: &[typeset::Piece],
        inset: impl Fn(usize) -> u32,
        mut height: impl FnMut(usize, usize, bool) -> Result<(u64, u64), Error>,
        // Minimum width including any conditional mark, and the mark alone.
        minimum: impl Fn(usize, usize) -> (u64, u64),
    ) -> Result<(typeset::Paragraph, Vec<Band>), Error> {
        let mut cursor = *self.cursor;
        let mut lines = vec![];
        let mut bands = vec![];
        let mut i = 0;
        let mut start = 0;
        while i < pieces.len() {
            let mut best = None;
            let mut up = 0;
            let mut down = 0;
            let mut from = start;
            for (j, part) in pieces.iter().enumerate().skip(i) {
                let (a, b) = height(from, part.visible, i == 0)?;
                up = up.max(a);
                down = down.max(b);
                from = part.end;
                let baseline = self.advance(cursor, up, i == 0);
                let (width, mark) = minimum(i, j + 1);
                let need = width + u64::from(inset(lines.len()));
                // Once the line has started, do not displace earlier words
                // below the obstacle to make room for one more word.
                let fit = |need| {
                    self.band(baseline, up, down, need).filter(|band| {
                        best.is_none_or(|(_, prior, _, _)| band.baseline - up <= prior)
                    })
                };
                let Some(band) = fit(need) else {
                    // A hyphen can be wider than the remaining letters.
                    // Try extending without it, but never accept this break.
                    if mark != 0 && !part.hard && fit(need - mark).is_some() {
                        continue;
                    }
                    break;
                };
                best = Some((j + 1, band.baseline - up, band, down));
                if part.hard {
                    break;
                }
            }
            let (end, _, band, down) = best.ok_or_else(|| self.overflow())?;
            let last = &pieces[end - 1];
            lines.push(typeset::Line {
                source: start..last.end,
                visible_end: last.visible,
                columns: (last.end_column - pieces[i].start_column) as u32,
            });
            bands.push(band);
            cursor = Cursor {
                last: Some((band.baseline, down)),
                title: self.slide.title,
                ..Cursor::default()
            };
            i = end;
            start = last.end;
        }
        Ok((
            typeset::Paragraph {
                lines,
                squared_slack: 0,
            },
            bands,
        ))
    }
}

#[cfg(test)]
mod steps;

#[cfg(test)]
mod tests {
    use super::*;

    fn inspect<T>(masks: &[Panel], f: impl FnOnce(&mut Area<'_>) -> T) -> T {
        let mut cursor = Cursor::default();
        let mut count = 0;
        let mut area = Area {
            title: false,
            center: false,
            display: None,
            slide: Slide {
                page: 0,
                step: 0,
                title: false,
                panel: None,
            },
            x: 32,
            width: 656,
            top: 32000,
            bottom: 373000,
            cursor: &mut cursor,
            masks,
            scale: 1.,
            leading: 25000,
            gap: 2000,
            before: Skip::default(),
            title_gap: 10000,
            count: &mut count,
        };
        f(&mut area)
    }

    #[test]
    fn display_skips_depend_on_the_preceding_line_and_preserve_author_space() {
        let gaps = |end, authored| {
            inspect(&[], |area| {
                area.center = true;
                area.cursor.end = Some(end);
                area.display = Some(11.);
                area.before = Skip::fixed(authored);
                area.line_extent(120., 80, true);
                (
                    area.before.minimum,
                    area.pending_skip(),
                    area.cursor.after.natural,
                )
            })
        };
        // The short skip applies up to and including the two-em boundary.
        assert_eq!(gaps(98., 0), (0, 0, 6500));
        assert_eq!(gaps(99., 0), (5000, 6000, 11000));
        assert_eq!(gaps(99., 8000), (8000, 3000, 11000));
        assert_eq!(gaps(99., 15000), (15000, 0, 11000));
    }

    fn rect(x: u32, width: u32) -> Panel {
        Panel {
            id: 0,
            x,
            y: 90,
            width,
            height: 180,
            wrap: true,
        }
    }

    #[test]
    fn discretionary_mark_may_be_wider_than_the_remaining_letters() {
        let pieces = [0..30, 30..250, 250..255]
            .into_iter()
            .enumerate()
            .map(|(i, columns)| typeset::Piece {
                end: i + 1,
                visible: i + 1,
                start_column: columns.start,
                end_column: columns.end,
                hard: i == 2,
                last: i == 2,
                heading: false,
                tracks_start: 0,
                tracks_end: 0,
            })
            .collect::<Vec<_>>();
        // At the second candidate, 250 + 16 does not fit beside the
        // obstacle. The full 255 units fit in the available 256 units.
        // Try both a displaced candidate and one with no band at all.
        for height in [180, 341] {
            inspect(
                &[Panel {
                    y: 32,
                    height,
                    ..rect(32, 400)
                }],
                |a| {
                    let (paragraph, bands) = a
                        .wrap(
                            &pieces,
                            |_| 0,
                            |_, _, _| Ok((16000, 2000)),
                            |i, j| {
                                let mark = if j == 2 { 16 } else { 0 };
                                (
                                    pieces[j - 1].end_column - pieces[i].start_column + mark,
                                    mark,
                                )
                            },
                        )
                        .unwrap();
                    assert_eq!(paragraph.lines.len(), 1);
                    assert_eq!(paragraph.lines[0].columns, 255);
                    assert_eq!((bands[0].units, bands[0].baseline), (256, 48000));
                },
            );
        }
    }

    #[test]
    fn exact_contacts_do_not_exclude_and_ties_favour_left() {
        inspect(&[rect(300, 120)], |a| {
            let line = |baseline| a.band(baseline, 16000, 2000, 50).map(|b| (b.left, b.units));
            assert_eq!(line(88000), Some((32., 656)));
            assert_eq!(line(88001), Some((32., 268)));
            assert_eq!(line(285999), Some((32., 268)));
            assert_eq!(line(286000), Some((32., 656)));
        });
    }
    #[test]
    fn widest_free_interval_after_union_and_full_width_skip() {
        inspect(&[rect(0, 100), rect(90, 70), rect(530, 100)], |a| {
            let band = a.band(100000, 16000, 2000, 300).unwrap();
            assert_eq!((band.left, band.units), (160., 370));
            let band = a.band(100000, 16000, 2000, 371).unwrap();
            assert_eq!((band.left, band.units, band.baseline), (32., 656, 286000));
        });
        inspect(&[rect(0, 720)], |a| {
            assert_eq!(a.band(100000, 16000, 2000, 50).unwrap().baseline, 286000);
            assert!(a.band(100000, 16000, 110000, 50).is_none());
        });
    }

    #[test]
    fn late_placement_wraps_earlier_text_and_overlay_keeps_its_own_cursor() {
        let book = Book::symmetric(super::super::Settings {
            width: 720.,
            height: 405.,
            margin_x: 32.,
            margin_y: 32.,
            leading: 25.,
            ..Default::default()
        });
        let body = Slide {
            page: 0,
            step: 0,
            title: false,
            panel: None,
        };
        let overlay = Slide {
            panel: Some(Panel {
                id: 1,
                wrap: false,
                ..rect(0, 720)
            }),
            ..body
        };
        let side = Slide {
            panel: Some(rect(32, 200)),
            ..body
        };
        let paragraphs = [body, overlay, side, body].map(|s| Paragraph {
            slide: Some(Box::new(s)),
            ..Default::default()
        });
        let mut flow = Flow::new(&paragraphs, &book, 2.).unwrap().unwrap();
        let mut a = flow.begin(body, 1., 0, None, None);
        assert_eq!(a.band(110000, 16000, 2000, 300).unwrap().left, 232.);
        assert_eq!(a.put(16000, 2000, true, None, 656).unwrap().baseline, 48000);
        let mut b = flow.begin(overlay, 1., 0, None, None);
        assert_eq!(
            b.put(16000, 2000, true, None, 720).unwrap().baseline,
            106000
        );
        let mut a = flow.begin(body, 1., 0, None, None);
        assert_eq!(a.put(16000, 2000, true, None, 656).unwrap().baseline, 73000);
        assert_eq!(flow.counts, [3]);
    }
}
