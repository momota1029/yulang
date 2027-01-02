//! A float that would start the next sheet leaves the
//! current column open to the text following it. Reflow that text
//! before committing to the position of the box.
use super::super::{columns::Region, cuts::Goals};
use super::{Error, PT, PageStyle, Paragraph, Role, Row, TopPlacement, vertical::mp};

impl PageStyle {
    pub(super) fn can_float(&self) -> bool {
        !self.columns && !self.custom
    }

    pub(super) fn place_floats(
        &self,
        rows: &mut [Row],
        ps: &[Paragraph],
        capacity: u64,
        goals: &Goals,
        paginate: impl Fn(&mut [Row]) -> Result<Vec<Region>, Error>,
    ) -> Result<Vec<Region>, Error> {
        // Work from natural dimensions on every attempt. The page
        // search distributes shrink, accumulates insertions and changes
        // the first line's ascent, none of which may be applied twice.
        let mut natural = rows.to_vec();
        let mut pages = paginate(rows)?;
        #[cfg(feature = "layout-trace")]
        super::super::layout_trace::accepted_js();
        let mut budget = rows.len().saturating_mul(8).max(65_536);
        let begins = |i: usize, rows: &[Row]| {
            ps[rows[i].paragraph].composition.float_start
                && (i == 0 || rows[i - 1].paragraph != rows[i].paragraph)
        };
        let mut page = 0;
        while page < pages.len() {
            let start = if page == 0 { 0 } else { pages[page - 1].end };
            let end = pages[page].end;
            let index = page;
            page += 1;
            let Some(site) = (start..end).find(|&i| begins(i, rows)) else {
                continue;
            };
            let Some(place) = ps[rows[site].paragraph].composition.float_top else {
                continue;
            };
            let deferred = site == start && start > 0;
            if rows[site].top_float
                || !deferred && place == TopPlacement::IfNeeded
                || site != start && rows[site].locked
            {
                continue;
            }
            let box_at = |first: usize| {
                let last = (first..end).find(|&i| {
                    let p = rows[i].paragraph;
                    ps[p].composition.float_end && rows.get(i + 1).is_none_or(|r| r.paragraph != p)
                })?;
                if (first + 1..=last).any(|i| begins(i, rows) || !rows[i].locked) {
                    return None;
                }
                let height = mp(self.caption_above(ps[rows[first].paragraph].composition.role))
                    + rows[first].up
                    + (rows[last].baseline - rows[first].baseline)
                    + rows[last].down
                    + self.caption_skip(ps[rows[last].paragraph].composition.role);
                Some((last + 1, height))
            };
            let Some((after, height)) = box_at(site) else {
                continue;
            };
            // article.cls uses a .7 top fraction. Its last float can
            // still move up when the column text precedes the float.
            let max_height = capacity * if self.xe == 0 { 85 } else { 70 } / 100;
            if height > max_height || self.xe == 0 && after == rows.len() {
                continue;
            }
            // Notes, repeated table heads and explicit reservations are
            // attached to source row numbers. Never permute them, move
            // a box across a forced break or overtake a second float.
            let fixed = |i: usize| {
                let r = &natural[i];
                let b = &ps[r.paragraph].composition;
                r.extra != 0
                    || r.top_float
                    || b.starts_page()
                    || b.need_lines != 0
                    || matches!(b.role, Role::Title | Role::Chapter | Role::Part)
                    || r.table
                        .as_ref()
                        .is_some_and(|t| t.long || t.repeat.is_some())
            };
            if (start..after).any(fixed) {
                continue;
            }
            // The standard top list can contain two floats. Preserve
            // the order of both boxes and of all intervening paragraphs.
            let second = if self.xe > 0
                && !deferred
                && let Some(at) = (after..end).find(|&i| begins(i, rows))
                && ps[rows[at].paragraph].composition.float_top == Some(TopPlacement::Preferred)
                && !rows[at].locked
                && let Some((next, extra)) = box_at(at)
                && height + mp(12. * PT) + extra <= max_height
                && !(after..next).any(fixed)
                && !goals.between(after, next)
            {
                Some((next, next - at))
            } else {
                None
            };
            let limit = if deferred {
                let max = pages.get(page).map_or(end, |p| p.end);
                (after..max)
                    .find(|&i| fixed(i) || begins(i, rows))
                    .unwrap_or(max)
            } else {
                after
            };
            if goals.between(start, limit) || rows.len() > budget {
                continue;
            }
            budget -= rows.len();
            // A trailing \newpage ships the preceding text, leaving
            // a deferred top float and the next paragraph on one sheet.
            // There are no intervening rows to move in this case.
            let at_break = deferred
                && limit == after
                && self.xe == 0
                && rows.get(after).is_some_and(|r| {
                    let b = &ps[r.paragraph].composition;
                    b.new_page && !b.clear_page && b.before_break.is_none()
                });
            let top = if deferred && !at_break {
                if limit == after {
                    continue;
                }
                // Test the preceding page with the box omitted. Only
                // move rows that the ordinary page builder would accept.
                let mut probe = natural[..site].to_vec();
                probe.extend_from_slice(&natural[after..limit]);
                let Ok(region) = paginate(&mut probe) else {
                    continue;
                };
                let Some(previous) = region.get(index - 1) else {
                    continue;
                };
                let top = previous.end;
                if top < site || top >= probe.len() || probe[top].locked {
                    continue;
                }
                top
            } else {
                start
            };
            let shift = |rows: &mut [Row]| {
                if deferred {
                    rows[site..top + (after - site)].rotate_left(after - site);
                } else {
                    rows[start..after].rotate_right(after - site);
                }
                rows[top].top_float = true;
                if let Some((next, len)) = second {
                    let offset = top + (after - site);
                    rows[offset..next].rotate_right(len);
                    rows[offset].top_float = true;
                }
            };
            let mut trial = natural.clone();
            shift(&mut trial);
            let Ok(next) = paginate(&mut trial) else {
                continue;
            };
            let count = after - site + second.map_or(0, |(_, len)| len);
            if (index == 0 || next.get(index - 1).is_some_and(|r| r.end == top))
                && next.get(index).is_some_and(|r| r.end > top + count)
            {
                shift(&mut natural);
                rows.swap_with_slice(&mut trial);
                pages = next;
                #[cfg(feature = "layout-trace")]
                super::super::layout_trace::accepted_js();
            }
        }
        Ok(pages)
    }
}

pub(super) fn resumes(prior: &[Row], ps: &[Paragraph]) -> bool {
    prior
        .last()
        .is_some_and(|r| ps[r.paragraph].composition.float_end)
        && prior
            .iter()
            .rev()
            .find(|r| r.top_float || ps[r.paragraph].composition.float_start && r.glyphs.start == 0)
            .is_some_and(|r| r.top_float)
}
