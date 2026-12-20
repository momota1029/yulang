//! One explicit frame per logical page. Flow and fixed panels have independent
//! cursors. All exclusions are known before breaking the first body line,
//! even if the corresponding panel occurs late in the source.
use super::{Error, Geometry, Paragraph, book::Book, typeset};
use std::{num::NonZeroU32, ops::Range};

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

#[derive(Clone, Copy, Default)]
struct Cursor {
    last: Option<(u64, u64)>,
    title: bool,
}

pub(super) struct Flow {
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
                previous = None;
            }
            if let Some(panel) = slide.panel {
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
        for page in &mut masks {
            page.sort_by_key(|r| r.x);
        }
        Ok(Some(Self {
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
    ) -> Area<'_> {
        if self.current.is_none_or(|old| old.page != slide.page) {
            self.body = Cursor::default();
            self.panel = Cursor::default();
        }
        if self.current.and_then(|s| s.panel) != slide.panel {
            self.panel = Cursor::default();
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
                self.top,
                self.bottom,
                &mut self.body,
                &self.masks[slide.page][..],
            )
        };
        // Small print may leave only a point between its cells. Reserve
        // that clearance even when a tall object increases the line height.
        let (leading, gap) = match pitch {
            Some(n) => (u64::from(n.get()), self.gap.min(1_000)),
            None => (self.leading, self.gap),
        };
        Area {
            slide,
            x,
            width,
            top,
            bottom,
            cursor,
            masks,
            scale,
            leading,
            gap,
            before: mpt(before),
            title_gap: if pitch.is_some() { 8000 } else { 10000 },
            count: &mut self.counts[slide.page],
        }
    }
}

fn mpt(x: u32) -> u64 {
    u64::from(x) * 1000
}

pub(super) struct Area<'a> {
    slide: Slide,
    x: u32,
    width: u32,
    top: u64,
    bottom: u64,
    cursor: &'a mut Cursor,
    masks: &'a [Panel],
    scale: f32,
    leading: u64,
    gap: u64,
    before: u64,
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
    pub fn units(&self, geo: &Geometry<'_>) -> u32 {
        if self.slide.panel.is_none() {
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
                    + if first { self.before } else { 0 }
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
            left: self.x as f32,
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
            before: 0,
            title_gap: 10000,
            count: &mut count,
        };
        f(&mut area)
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
        let mut a = flow.begin(body, 1., 0, None);
        assert_eq!(a.band(110000, 16000, 2000, 300).unwrap().left, 232.);
        assert_eq!(a.put(16000, 2000, true, None, 656).unwrap().baseline, 48000);
        let mut b = flow.begin(overlay, 1., 0, None);
        assert_eq!(
            b.put(16000, 2000, true, None, 720).unwrap().baseline,
            106000
        );
        let mut a = flow.begin(body, 1., 0, None);
        assert_eq!(a.put(16000, 2000, true, None, 656).unwrap().baseline, 73000);
        assert_eq!(flow.counts, [3]);
    }
}
