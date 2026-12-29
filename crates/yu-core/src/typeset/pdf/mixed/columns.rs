//! Two-column page cuts. In the common case with no spanning panels the suffix
//! table depends on the regular column height only. Only the opening
//! spread has shorter columns, so it needs no extra dimension in the DP.
use super::{
    Error, Row,
    cuts::{Metrics, chain, prefix},
    pagination, typeset,
};
use std::cmp::Reverse;

mod spanning;
pub(super) use spanning::plan as plan_spanning;

pub(super) struct Region {
    pub end: usize,
    pub top: u64,
    pub bottom: u64,
    pub right: bool,
    pub new_page: bool,
}

struct Lines<'a> {
    rows: &'a [Row],
    inside: Vec<bool>,
    bound: usize,
}

impl<'a> Lines<'a> {
    fn measure(rows: &'a mut [Row], metrics: Metrics) -> Result<Self, Error> {
        let Metrics {
            height,
            leading,
            gap,
        } = metrics;
        chain(rows, height, leading, gap)?;
        let mut total = 0u64;
        let n = rows.len();
        let mut inside = vec![false; n + 1];
        for i in 0..n {
            total = total.checked_add(rows[i].extra).ok_or(Error::Overflow)?;
            rows[i].extra = total;
            inside[i] = i > 0 && rows[i - 1].paragraph == rows[i].paragraph;
        }
        Ok(Self {
            rows,
            inside,
            bound: (height.get() / leading).saturating_add(1) as usize,
        })
    }

    fn used(&self, i: usize, j: usize) -> u64 {
        let a = &self.rows[i];
        let b = &self.rows[j - 1];
        a.up + (b.baseline - a.baseline) + b.down + super::cuts::insertion(self.rows, i, b)
    }

    fn cuts(&self, i: usize, capacity: u64) -> impl Iterator<Item = usize> + '_ {
        let n = self.rows.len();
        (i + 1..=n.min(i.saturating_add(self.bound))).filter(move |&j| {
            !self.rows[i].locked
                && (j == n || !self.rows[j].locked)
                && pagination::legal(&self.inside, i, j)
                && self.used(i, j) <= capacity
        })
    }

    // Prefer fewer remaining pages, then more text on this page.
    fn right(&self, i: usize, capacity: u64, remaining: &[usize]) -> Option<usize> {
        self.cuts(i, capacity)
            .filter(|&j| remaining[j] != usize::MAX)
            .min_by_key(|&j| (remaining[j].div_ceil(2), Reverse(j)))
    }
}

pub(super) fn plan(
    rows: &mut [Row],
    metrics: Metrics,
    front: usize,
    space: u64,
) -> Result<Vec<Region>, Error> {
    let full = u64::from(metrics.height.get());
    let lines = Lines::measure(rows, metrics)?;
    let n = lines.rows.len();
    let mut regions = Vec::new();
    let mut top = 0;
    let mut bottom = full;
    if front > 0 {
        if lines.used(0, front) > full {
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
        bottom -= prefix(lines.rows, front);
        top = lines.used(0, front) - prefix(lines.rows, front) + space;
    }

    // Every two regular columns fit on one page. For each suffix store
    // its minimum column count and the best cut if it starts on the right.
    let mut remaining = vec![usize::MAX; n + 1];
    let mut right = vec![None; n + 1];
    remaining[n] = 0;
    for i in (front..n).rev() {
        if let Some(k) = lines.cuts(i, full).map(|j| remaining[j]).min() {
            remaining[i] = k.saturating_add(1);
        }
        right[i] = lines.right(i, full, &remaining);
    }

    let mut start = front;
    let mut opening = front > 0;
    while start < n {
        let height = bottom.saturating_sub(top);
        let mut best = None;
        for cut in lines.cuts(start, height) {
            let end = if opening {
                lines.right(cut, height, &remaining)
            } else {
                right[cut]
            }
            .unwrap_or(cut);
            if remaining[end] == usize::MAX {
                continue;
            }
            let balance = if end == n {
                let r = if end == cut { 0 } else { lines.used(cut, end) };
                lines.used(start, cut).abs_diff(r)
            } else {
                0
            };
            let key = (
                remaining[end].div_ceil(2),
                Reverse(end),
                balance,
                Reverse(cut),
            );
            if best.is_none_or(|old| key < old) {
                best = Some(key)
            }
        }
        if let Some((_, Reverse(end), _, Reverse(cut))) = best {
            regions.push(Region {
                end: cut,
                top,
                bottom,
                right: false,
                new_page: !opening,
            });
            if end > cut {
                regions.push(Region {
                    end,
                    top,
                    bottom,
                    right: true,
                    new_page: false,
                });
            }
            start = end;
        } else if !opening {
            return Err(typeset::Error::NoPagination.into());
        }
        // If no legal first fragment fits, the opening occupies a page.
        opening = false;
        top = 0;
        bottom = full;
    }
    Ok(regions)
}
