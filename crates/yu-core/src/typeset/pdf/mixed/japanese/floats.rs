//! A jsclasses float that would start the next sheet leaves the
//! current column open to the text following it. Reflow that text
//! before committing to the position of the box.
use super::super::{columns::Region, cuts::Goals};
use super::{Error, PageStyle, Paragraph, Role, Row, TopPlacement};

impl PageStyle {
    pub(super) fn can_float(&self) -> bool {
        self.xe == 0 && !self.columns && !self.custom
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
            let Some(last) = (site..end).find(|&i| {
                let p = rows[i].paragraph;
                ps[p].composition.float_end && rows.get(i + 1).is_none_or(|r| r.paragraph != p)
            }) else {
                continue;
            };
            let after = last + 1;
            let height = rows[site].up
                + (rows[last].baseline - rows[site].baseline)
                + rows[last].down
                + self.caption_skip(ps[rows[last].paragraph].composition.role);
            // jsclasses sets \topfraction to .85. Leave larger boxes
            // and material that already occupies an entire page alone.
            if height * 100 > capacity * 85
                || after == rows.len()
                || (site + 1..after).any(|i| begins(i, rows) || !rows[i].locked)
            {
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
            let top = if deferred {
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
            };
            let mut trial = natural.clone();
            shift(&mut trial);
            let Ok(next) = paginate(&mut trial) else {
                continue;
            };
            if (index == 0 || next.get(index - 1).is_some_and(|r| r.end == top))
                && next
                    .get(index)
                    .is_some_and(|r| r.end > top + (after - site))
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
