//! Disjoint half-open intervals in logical row-major order. Record a
//! successful write once, without a bitmap the size of the dataset.
use std::collections::BTreeMap;
use std::ops::Range;

#[derive(Default)]
pub(super) struct Coverage(BTreeMap<usize, usize>);

impl Coverage {
    pub fn contains(&self, span: Range<usize>) -> bool {
        span.is_empty()
            || self
                .0
                .range(..=span.start)
                .next_back()
                .is_some_and(|(_, &hi)| hi >= span.end)
    }

    pub fn insert(&mut self, span: Range<usize>) {
        if span.is_empty() {
            return;
        }
        let (mut lo, mut hi) = (span.start, span.end);
        if let Some((&a, &b)) = self.0.range(..=lo).next_back()
            && b >= lo
        {
            if b >= hi {
                return;
            }
            lo = a;
            self.0.remove(&a);
        }
        while let Some((&a, &b)) = self.0.range(lo..=hi).next() {
            self.0.remove(&a);
            hi = hi.max(b);
        }
        self.0.insert(lo, hi);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn overlaps_and_out_of_order_ranges_agree_with_written_cells() {
        const N: usize = 17;
        let mut entered = [false; N];
        let mut covered = Coverage::default();
        for span in [
            13..16,
            4..5,
            13..13,
            1..3,
            6..9,
            7..11,
            9..16,
            0..2,
            4..7,
            16..17,
            2..4,
            5..12,
        ] {
            entered[span.clone()].fill(true);
            covered.insert(span);
            for i in 0..=N {
                for j in i..=N {
                    assert_eq!(covered.contains(i..j), entered[i..j].iter().all(|&v| v));
                }
            }
        }
        assert_eq!(covered.0, BTreeMap::from([(0, N)]));
    }
}
