//! Page breaks for measured or unit-height lines after rendering. See
//! spec/yumark.md and Yulang.Pagination. No renderer runs during search.
use std::cmp::Reverse;
use std::num::NonZeroU32;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Layout {
    /// Line counts per page in reading order, including the last page.
    pub lines: Vec<u32>,
    pub squared_slack: u128,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Limit {
    Lines,
    Allocation,
}

/// Place every line once, minimizing page count, then squared slack,
/// then preferring fuller earlier pages. `Ok(None)` means no legal split.
/// The caller's line budget bounds the size of the suffix table, not
/// which placements are considered. Zero paragraphs produce zero pages.
pub fn paginate(
    capacity: NonZeroU32,
    paragraphs: &[NonZeroU32],
    max_lines: usize,
) -> Result<Option<Layout>, Limit> {
    paginate_by(
        capacity,
        paragraphs,
        max_lines,
        capacity.get(),
        Fragments::Pairs,
        |i, j| (j - i) as u64,
        |_| 0,
    )
}

#[derive(Clone, Copy)]
pub(crate) enum Fragments {
    /// The public unit-line algorithm keeps at least two lines together.
    Pairs,
    /// The printer has priced or locked the first and last boundary of
    /// each paragraph. Still reject a one-line page in its middle.
    Priced,
}

// A nonempty interval is measured in the same units as capacity. The
// supplied upper bound on rows per page limits the number of candidates.
pub(crate) fn paginate_by(
    capacity: NonZeroU32,
    paragraphs: &[NonZeroU32],
    max_lines: usize,
    max_take: u32,
    fragments: Fragments,
    height: impl Fn(usize, usize) -> u64,
    // Cost in squared height units. The public unit-line algorithm
    // supplies zero. The printer can prefer a complete last word.
    penalty: impl Fn(usize) -> u64,
) -> Result<Option<Layout>, Limit> {
    let capacity = capacity.get() as usize;
    let total = paragraphs.iter().try_fold(0usize, |sum, n| {
        sum.checked_add(n.get() as usize)
            .filter(|&lines| lines <= max_lines)
            .ok_or(Limit::Lines)
    })?;
    if total == 0 || (total <= max_take as usize && height(0, total) <= capacity as u64) {
        let mut lines = Vec::new();
        if total != 0 {
            lines.try_reserve_exact(1).map_err(|_| Limit::Allocation)?;
            lines.push(total as u32);
        }
        return Ok(Some(Layout {
            lines,
            squared_slack: if total == 0 {
                0
            } else {
                slack(capacity, height(0, total) as usize)
            },
        }));
    }

    // inside[i] iff the lines immediately before and after i belong
    // to one paragraph. The two ends of the document are boundaries.
    let size = total.checked_add(1).ok_or(Limit::Lines)?;
    let mut inside = filled(size, false)?;
    let mut start = 0;
    for n in paragraphs {
        let end = start + n.get() as usize;
        inside[start + 1..end].fill(true);
        start = end;
    }

    // Each entry stores one first step. All of its possible successors
    // have already been solved, including the empty suffix at total.
    let mut table = filled(size, None)?;
    table[total] = Some(Choice {
        pages: 0,
        cost: 0,
        take: 0,
    });
    for i in (0..total).rev() {
        let mut best: Option<Choice> = None;
        for take in (1..=(max_take as usize).min(total - i)).rev() {
            let j = i + take;
            let Some(rest) = table[j] else { continue };
            let allowed = match fragments {
                Fragments::Pairs => legal(&inside, i, j),
                Fragments::Priced => take > 1 || !inside[i] || !inside[j],
            };
            if !allowed {
                continue;
            }
            let used = height(i, j);
            if used > capacity as u64 {
                continue;
            }
            let price = (slack(capacity, used as usize) as u64).saturating_add(penalty(j));
            let choice = Choice {
                pages: rest.pages + 1,
                cost: rest.cost + u128::from(price),
                take: take as u32,
            };
            if best.is_none_or(|prev| choice.key() < prev.key()) {
                best = Some(choice);
            }
            if j == total {
                break; // Only one possible one-page solution.
            }
        }
        table[i] = best;
    }

    let Some(first) = table[0] else {
        return Ok(None);
    };
    let mut lines = Vec::new();
    lines
        .try_reserve_exact(first.pages)
        .map_err(|_| Limit::Allocation)?;
    let mut i = 0;
    let mut squared_slack = 0;
    while i < total {
        let take = table[i].expect("chosen suffix is reachable").take;
        lines.push(take);
        // Report physical slack even when a preference changed the cut.
        squared_slack += slack(capacity, height(i, i + take as usize) as usize);
        i += take as usize;
    }
    Ok(Some(Layout {
        lines,
        squared_slack,
    }))
}

// Pagination.edges_iff. At a cut inside a paragraph, its fragment on
// this page must include the adjacent line as well. Check both ends
// even for pages lying entirely inside a single long paragraph.
pub(crate) fn legal(inside: &[bool], i: usize, j: usize) -> bool {
    (!inside[i] || (i + 1 < j && inside[i + 1])) && (!inside[j] || (i + 1 < j && inside[j - 1]))
}

#[derive(Clone, Copy)]
struct Choice {
    cost: u128,
    pages: usize,
    take: u32,
}

impl Choice {
    // Document.compare_pages. Equal first steps have the same successor.
    fn key(self) -> (usize, u128, Reverse<u32>) {
        (self.pages, self.cost, Reverse(self.take))
    }
}

// A page costs less than 2^64. Even one page per line fits in u128
// on 32- and 64-bit targets.
fn slack(capacity: usize, used: usize) -> u128 {
    ((capacity - used) as u128).pow(2)
}

fn filled<T: Copy>(size: usize, item: T) -> Result<Vec<T>, Limit> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(size)
        .map_err(|_| Limit::Allocation)?;
    values.resize(size, item);
    Ok(values)
}
