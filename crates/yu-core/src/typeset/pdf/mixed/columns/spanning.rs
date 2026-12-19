//! A page can alternate between full-width panels and pairs of columns.
//! The two columns above a panel finish at the same depth, including
//! their own notes. There is no width or partial height in the suffix
//! table: every suffix after a page break starts at the top of a page.
use super::super::Paragraph;
use super::{Error, Lines, Metrics, Region, Reverse, Row, pagination, prefix, typeset};

pub(in super::super) fn plan(
    rows: &mut [Row],
    metrics: Metrics,
    front: usize,
    space: u64,
    paragraphs: &[Paragraph],
) -> Result<Vec<Region>, Error> {
    let lines = Lines::measure(rows, metrics)?;
    let n = lines.rows.len();
    let full = u64::from(metrics.height.get());
    let mut bands: Vec<Band> = Vec::new();
    for (i, row) in lines.rows.iter().enumerate().skip(front) {
        let wide = paragraphs[row.paragraph].full_width;
        if let Some(last) = bands.last_mut()
            && last.wide == wide
        {
            last.end = i + 1;
        } else {
            bands.push(Band {
                start: i,
                end: i + 1,
                wide,
            });
        }
    }
    let layout = Layout { lines, metrics };
    let mut suffix = vec![None; n + 1];
    suffix[n] = Some(Choice { pages: 0, end: n });
    for (k, band) in bands.iter().enumerate().rev() {
        for i in (band.start..band.end).rev() {
            if !layout.locked(i) {
                suffix[i] = layout.choose(i, &bands[k..], full, &suffix, false);
            }
        }
    }
    let mut regions = Vec::new();
    let mut top = 0;
    let mut bottom = full;
    let mut choice = suffix[front];
    if front > 0 {
        let height = layout.lines.used(0, front);
        if height > full {
            return Err(Error::Furniture(
                "full-width opening exceeds one page".into(),
            ));
        }
        regions.push(Region {
            end: front,
            top,
            bottom,
            right: false,
            new_page: true,
        });
        let notes = prefix(layout.lines.rows, front);
        top = height - notes + space;
        bottom -= notes;
        choice = layout.choose(front, &bands, bottom.saturating_sub(top), &suffix, true);
    }
    let mut start = front;
    let mut k = 0;
    let mut new_page = front == 0;
    let mut limits = Vec::new();
    while start < n {
        let end = choice.ok_or(typeset::Error::NoPagination)?.end;
        let count = bands[k..].iter().take_while(|b| b.start < end).count();
        let page = &bands[k..k + count];
        layout.reserve(page, end, bottom, &mut limits)?;
        for &band in page {
            let stop = band.end.min(end);
            let fragment = Band {
                start,
                end: stop,
                ..band
            };
            let room = limits
                .pop()
                .unwrap_or(bottom)
                .checked_sub(top)
                .ok_or(typeset::Error::NoPagination)?;
            let aim = if stop == band.end {
                Aim::Balance
            } else {
                Aim::FillLeft
            };
            let spread = layout
                .fit(fragment, room, stop < end, aim)
                .ok_or(typeset::Error::NoPagination)?;
            // A panel closes the preceding columns. Only the last band
            // on a page extends its footnote area to the page bottom.
            let floor = if stop == end {
                bottom
            } else {
                top + spread.height
            };
            regions.push(Region {
                end: spread.cut,
                top,
                bottom: floor,
                right: false,
                new_page,
            });
            if spread.cut < stop {
                regions.push(Region {
                    end: stop,
                    top,
                    bottom: floor,
                    right: true,
                    new_page: false,
                });
            }
            if stop == band.end {
                k += 1;
            }
            start = stop;
            new_page = false;
            top += spread.advance;
        }
        top = 0;
        bottom = full;
        choice = suffix[end];
        new_page = true;
    }
    Ok(regions)
}

#[derive(Clone, Copy)]
struct Band {
    start: usize,
    end: usize,
    wide: bool,
}

#[derive(Clone, Copy)]
struct Choice {
    pages: usize,
    end: usize,
}

enum Aim {
    Compact,
    Balance,
    FillLeft,
}

struct Spread {
    cut: usize,
    height: u64,
    advance: u64,
}

struct Layout<'a> {
    lines: Lines<'a>,
    metrics: Metrics,
}

impl Layout<'_> {
    fn locked(&self, index: usize) -> bool {
        self.lines.rows.get(index).is_some_and(|row| row.locked)
    }

    fn legal(&self, start: usize, end: usize) -> bool {
        pagination::legal(&self.lines.inside, start, end)
    }

    fn choose(
        &self,
        mut start: usize,
        bands: &[Band],
        mut room: u64,
        suffix: &[Option<Choice>],
        opening: bool,
    ) -> Option<Choice> {
        let mut best = None;
        let mut consider = |end: usize| {
            if let Some(next) = suffix[end] {
                let key = (next.pages, Reverse(end));
                if best.is_none_or(|old| key < old) {
                    best = Some(key);
                }
            }
        };
        if opening {
            consider(start);
        }
        for &band in bands {
            let limit = start.saturating_add(self.lines.bound.saturating_mul(if band.wide {
                1
            } else {
                2
            }));
            self.partial(start, band, limit, room, &mut consider);
            if band.end > limit {
                break;
            }
            let Some(spread) = self.fit(Band { start, ..band }, room, true, Aim::Compact) else {
                break;
            };
            consider(band.end);
            let Some(rest) = room.checked_sub(spread.advance) else {
                break;
            };
            room = rest;
            start = band.end;
        }
        best.map(|(pages, Reverse(end))| Choice {
            pages: pages + 1,
            end,
        })
    }

    // Test all page ends inside a band in one pass. A later feasible
    // left cut only reduces the space needed on the right. Retain the
    // latest such cut with at least two rows remaining; the one-row
    // tail needs its own paragraph-boundary test.
    fn partial(
        &self,
        start: usize,
        band: Band,
        limit: usize,
        room: u64,
        mut consider: impl FnMut(usize),
    ) {
        let left = |k| !self.locked(k) && self.legal(start, k) && self.lines.used(start, k) <= room;
        let mut latest = None;
        for j in start + 1..=limit.min(band.end - 1) {
            if !band.wide && j >= start + 3 && left(j - 2) && self.legal(j - 2, band.end) {
                latest = Some(j - 2);
            }
            if self.locked(j) || !self.legal(start, j) {
                continue;
            }
            let right = |k| self.legal(k, j) && self.lines.used(k, j) <= room;
            if self.lines.used(start, j) <= room
                || (!band.wide
                    && ((j >= start + 2 && left(j - 1) && right(j - 1))
                        || latest.is_some_and(right)))
            {
                consider(j);
            }
        }
    }

    // Page breaks are now fixed. Reserve only the least height required by
    // later bands on this page, including notes and clearance. This lets
    // each earlier pair of columns spend slack on a better balance without
    // displacing the next panel, its caption, or the text below it.
    fn reserve(
        &self,
        page: &[Band],
        end: usize,
        mut bottom: u64,
        limits: &mut Vec<u64>,
    ) -> Result<(), Error> {
        limits.clear();
        for &band in page.iter().skip(1).rev() {
            let part = Band {
                end: band.end.min(end),
                ..band
            };
            let spread = self
                .fit(part, bottom, part.end < end, Aim::Compact)
                .ok_or(typeset::Error::NoPagination)?;
            bottom = bottom
                .checked_sub(spread.advance)
                .ok_or(typeset::Error::NoPagination)?;
            limits.push(bottom);
        }
        Ok(())
    }

    // A width transition has no page break, so a keep can cross it.
    fn fit(&self, band: Band, room: u64, followed: bool, aim: Aim) -> Option<Spread> {
        let Band { start, end, wide } = band;
        let next = self.lines.rows.get(end).filter(|_| followed);
        let after = |last: usize, used: u64| {
            let Some(next) = next else { return used };
            let below = self.lines.rows[last - 1].down;
            let clear = u64::from(self.metrics.leading.get()).saturating_sub(below + next.up);
            used + next.before + clear.max(u64::from(self.metrics.gap))
        };
        let mut best = None;
        let first = if wide { end } else { start + 1 };
        for cut in (first..=end).rev() {
            if !self.legal(start, cut) {
                continue;
            }
            let left = self.lines.used(start, cut);
            if left > room {
                continue;
            }
            let right = if cut == end {
                0
            } else {
                if self.locked(cut) || !self.legal(cut, end) {
                    continue;
                }
                self.lines.used(cut, end)
            };
            if right > room {
                continue;
            }
            let height = left.max(right);
            let advance = if right == 0 {
                after(cut, left)
            } else {
                after(cut, left).max(after(end, right))
            };
            let spread = Spread {
                cut,
                height,
                advance,
            };
            let key = match aim {
                // During page search this band may itself finish a page,
                // even if clearance for the next band exceeds the space.
                Aim::Compact => (advance, left.abs_diff(right), Reverse(cut)),
                Aim::Balance if advance <= room => (0, left.abs_diff(right), Reverse(cut)),
                Aim::Balance => continue,
                Aim::FillLeft => return Some(spread),
            };
            if best.as_ref().is_none_or(|(old, _)| key < *old) {
                best = Some((key, spread));
            }
        }
        best.map(|(_, spread)| spread)
    }
}

#[cfg(test)]
mod tests;
