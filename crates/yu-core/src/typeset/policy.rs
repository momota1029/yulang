//! Local costs for the opt-in weighted layout. See Yulang.WeightedLayout.
use super::{Error, Piece};

/// Weights are nonnegative. The last line's target is a percentage of
/// the measure. Paragraph separations are thousandths of the leading.
#[derive(Clone, Copy, Debug)]
pub struct Policy {
    pub target: u8,
    pub line: u16,
    pub tail: u16,
    pub tracking: u16,
    pub page: u16,
    pub gap: u16,
    pub low: u16,
    pub normal: u16,
    pub high: u16,
}

#[derive(Clone, Copy)]
pub(super) struct Weighted<'a> {
    pub policy: Policy,
    pub headings: &'a [bool],
    pub em: u32,
    pub height: u64,
}

fn square(n: u64) -> u128 {
    (n as u128).pow(2)
}

// Avoid multiplying a squared page dimension by the precision before
// dividing. The fractional remainder is strictly below scale squared.
fn normalize(cost: u128, scale: u64) -> u128 {
    let d = square(scale);
    cost / d * 1_000_000_000 + (cost % d) * 1_000_000_000 / d
}

fn spread(n: u64, total: u64, target: u64) -> u128 {
    let base = total.checked_div(n).unwrap_or(0);
    let rest = total - base * n;
    (n - rest) as u128 * square(base.abs_diff(target))
        + rest as u128 * square((base + 1).abs_diff(target))
}

impl Weighted<'_> {
    pub(super) fn validate(self, paragraphs: usize) -> Result<(), Error> {
        let p = self.policy;
        if p.target > 100
            || p.low > p.normal
            || p.normal > p.high
            || self.headings.len() != paragraphs
        {
            return Err(Error::InvalidPolicy);
        }
        Ok(())
    }

    pub(super) fn horizontal(self, width: u32, first: &Piece, last: &Piece) -> u128 {
        let p = self.policy;
        let width = width as u64;
        let used = last.end_column - first.start_column;
        let cost = if last.last {
            let short = (p.target as u64 * width).saturating_sub(100 * used);
            p.tail as u128 * square(short)
        } else {
            let slack = width - used;
            let gaps = last.tracks_end - first.tracks_start;
            let stretch = if last.hard {
                0
            } else {
                slack.min(gaps * (self.em / 8) as u64)
            };
            10000 * (p.line as u128 * square(slack) + p.tracking as u128 * spread(gaps, stretch, 0))
        };
        normalize(cost, 100 * width)
    }
}

impl Policy {
    /// Pick the smallest minimizing total spacing before rounding the page cost.
    /// Raising the total by one increases a shortest gap by one. Its
    /// marginal squared cost never decreases, nor does the margin's.
    pub(super) fn close(self, height: u64, rows: usize, gaps: usize) -> Option<(u64, u128)> {
        let room = height.checked_sub(rows as u64 * 1000)?;
        let n = gaps as u64;
        let mut lo = n * self.low as u64;
        let mut hi = room.min(n * self.high as u64);
        if lo > hi {
            return None;
        }
        let raw = |t: u64| {
            self.page as u128 * square(room - t)
                + self.gap as u128 * spread(n, t, self.normal as u64)
        };
        while lo < hi {
            let mid = (lo + hi) / 2;
            if raw(mid) <= raw(mid + 1) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        Some((lo, normalize(raw(lo), height)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binary_search_matches_every_legal_allocation() {
        // Enumerate individual gaps, independent of equal distribution.
        for page in [0, 1, 5] {
            for gap in [0, 1, 3] {
                for normal in 1..=4 {
                    let p = Policy {
                        line: 1,
                        tail: 16,
                        tracking: 1,
                        target: 40,
                        page,
                        gap,
                        low: 1,
                        normal,
                        high: 4,
                    };
                    for room in 0..=18 {
                        let mut best = None;
                        for a in 1..=4u64 {
                            for b in 1..=4u64 {
                                for c in 1..=4u64 {
                                    let t = a + b + c;
                                    if t > room {
                                        continue;
                                    }
                                    let distortion = [a, b, c]
                                        .into_iter()
                                        .map(|v| square(v.abs_diff(normal as u64)))
                                        .sum::<u128>();
                                    let raw =
                                        page as u128 * square(room - t) + gap as u128 * distortion;
                                    let candidate = (raw, t);
                                    if best.is_none_or(|b| candidate < b) {
                                        best = Some(candidate);
                                    }
                                }
                            }
                        }
                        assert_eq!(
                            p.close(4000 + room, 4, 3),
                            best.map(|(v, t)| (t, normalize(v, 4000 + room)))
                        );
                    }
                }
            }
        }
    }
}
