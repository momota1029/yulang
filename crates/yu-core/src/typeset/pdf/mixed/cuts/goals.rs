//! A local page-height adjustment belongs to a position in the vertical
//! list. Searching different breaks must not consume it. Sparse prefix
//! sums let each candidate see just the changes on its own sheet.
use super::{Book, NonZeroU32, Paragraph, Range};

#[derive(Clone, Default)]
pub(in super::super) struct Goals {
    sums: Vec<(usize, i64, usize)>,
    extra: u64,
}

impl Goals {
    pub(super) fn new(
        book: &Book,
        ranges: &[Range<usize>],
        ps: &[Paragraph],
        leading: NonZeroU32,
    ) -> Self {
        let mut sums = Vec::new();
        let Some(last) = ranges.last() else {
            return Self::default();
        };
        for &(i, change) in &book.page_adjustments {
            // Before a heading's break penalty the insertion has already
            // reached the page builder. After an explicit page break
            // (or at the start) it belongs to the next sheet.
            let at = ranges.get(i).map_or(last.end, |span| {
                span.start + usize::from(i == 0 || ps[i].composition.starts_page())
            });
            let lines = f64::from(change.lines) * f64::from(leading.get());
            let points = f64::from(change.points) * 72_000. / 72.27;
            sums.push((
                at,
                (lines + points).round() as i64,
                usize::from(change.compact),
            ));
        }
        sums.sort_unstable_by_key(|r| r.0);
        let mut delta = 0i64;
        let mut compact = 0;
        let mut extra = 0u64;
        for (_, step, count) in &mut sums {
            extra = extra.saturating_add((*step).max(0) as u64);
            delta = delta.saturating_add(*step);
            compact += *count;
            *step = delta;
            *count = compact;
        }
        // A positive extension uses the bottom margin, never a position
        // below the physical sheet.
        extra = extra.min((book.bottom.max(0.) * 1000.) as u64);
        Self { sums, extra }
    }

    fn prefix(&self, end: usize) -> (i64, usize) {
        let n = self.sums.partition_point(|&(at, _, _)| at <= end);
        if n == 0 {
            (0, 0)
        } else {
            (self.sums[n - 1].1, self.sums[n - 1].2)
        }
    }

    pub(in super::super) fn between(&self, first: usize, end: usize) -> bool {
        let i = self.sums.partition_point(|&(at, _, _)| at <= first);
        self.sums.get(i).is_some_and(|r| r.0 <= end)
    }

    pub(super) fn maximum(&self, height: NonZeroU32) -> NonZeroU32 {
        height.saturating_add(self.extra.min(u64::from(u32::MAX)) as u32)
    }

    pub(in super::super) fn sheet(&self, height: u64, first: usize, end: usize) -> (u64, bool) {
        if self.sums.is_empty() {
            return (height, false);
        }
        let (start, n) = self.prefix(first);
        let (stop, m) = self.prefix(end);
        let delta = stop.saturating_sub(start);
        let cap = height.saturating_add_signed(delta).min(height + self.extra);
        (cap, m > n)
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::{Settings, book::PageAdjustment};
    use super::*;

    #[test]
    fn local_goals_do_not_follow_an_earlier_candidate_or_leak_to_next_sheet() {
        let mut book = Book::symmetric(Settings::default());
        book.bottom = 30.;
        let change = |s| PageAdjustment::parse(s).unwrap();
        book.page_adjustments = vec![
            (0, change("normal 1 0")),
            (2, change("compact -0.5 0")),
            (2, change("normal 0 2")),
            (4, change("normal 4 0")),
        ];
        let ps: Vec<_> = (0..4).map(|_| Paragraph::default()).collect();
        let goals = Goals::new(
            &book,
            &[0..2, 2..5, 5..7, 7..9],
            &ps,
            NonZeroU32::new(12_000).unwrap(),
        );
        // Look past the insertion, then choose an earlier legal cut.
        assert_eq!(goals.sheet(50_000, 0, 6), (57_993, true));
        assert_eq!(goals.sheet(50_000, 0, 4), (62_000, false));
        assert_eq!(goals.sheet(50_000, 4, 5), (45_993, true));
        assert_eq!(goals.sheet(50_000, 5, 8), (50_000, false));
        // A final request can consume the margin, but not more.
        assert_eq!(goals.sheet(50_000, 8, 9), (80_000, false));
    }

    #[test]
    fn page_adjustments_require_finite_lengths_and_known_modes() {
        for spec in [
            "normal NaN 0",
            "normal 0 inf",
            "compact 1",
            "normal 0 2pt",
            "auto 0 0",
            "compact 1025 0",
            "normal 1 2 extra",
        ] {
            assert!(PageAdjustment::parse(spec).is_err(), "{spec}");
        }
    }
}
