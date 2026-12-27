//! Vertical glue in an AMS article. The natural baseline chain is shared
//! by all candidate pages. Prefix sums let the page breaker test flexible
//! skips without remeasuring a paragraph or moving any ink.
use super::super::{ArticleSkip, NonZeroU32, Paragraph, Row};

#[derive(Default, Clone, Copy)]
struct Flex {
    plus: u64,
    minus: u64,
}

#[derive(Default)]
pub(in super::super) struct Skips {
    sums: Vec<Flex>,
}

impl Skips {
    pub(in super::super) fn is_empty(&self) -> bool {
        self.sums.is_empty()
    }

    pub(in super::super) fn measure(
        paragraphs: &[Paragraph],
        rows: &mut [Row],
        leading: NonZeroU32,
    ) -> Self {
        let lead = u64::from(leading.get());
        let medium = 7 * lead / 20;
        let mut sums = Vec::with_capacity(rows.len());
        let mut sum = Flex::default();
        let mut previous = None;
        for row in rows {
            let p = &paragraphs[row.paragraph];
            let before = row.before;
            if before > 0 && row.table.is_none() && previous != Some(row.paragraph) {
                let display =
                    p.display_math || previous.is_some_and(|i: usize| paragraphs[i].display_math);
                // The document stream rounds paragraph gaps to points.
                // An explicit larger skip or a front-matter gap wins and
                // must not acquire the elasticity of a class default.
                let matches = |width: u64| before.abs_diff(width) <= 500;
                let (natural, plus, minus) = match p.article_skip {
                    ArticleSkip::Section if matches(7 * lead / 10) => (7 * lead / 10, lead, 0),
                    ArticleSkip::Minor if matches(lead / 2) => (lead / 2, 7 * lead / 10, 0),
                    ArticleSkip::Theorem if matches(lead / 2) => (lead / 2, lead / 5, lead / 5),
                    ArticleSkip::Proof if matches(lead / 2) => (lead / 2, lead / 2, 0),
                    _ if display
                        && (before == medium
                            || before == medium / 2
                            || before == 2 * medium
                            || before == medium + medium / 2) =>
                    {
                        (before, before, 0)
                    }
                    _ => (before, 0, 0),
                };
                row.before = natural;
                sum.plus += plus;
                sum.minus += minus;
            }
            sums.push(sum);
            previous = Some(row.paragraph);
        }
        Self { sums }
    }

    // The gap above the first line is discarded at a page break.
    fn range(&self, first: usize, end: usize) -> Flex {
        let a = self.sums[first];
        let b = self.sums[end - 1];
        Flex {
            plus: b.plus - a.plus,
            minus: b.minus - a.minus,
        }
    }

    pub(in super::super) fn cost(
        &self,
        first: usize,
        end: usize,
        used: u64,
        height: u64,
        forced: bool,
    ) -> u64 {
        let space = self.range(first, end);
        if used > height {
            if used - height > space.minus {
                return u64::MAX;
            }
            // The common page breaker scores the square of unused height.
            // A full shrink is feasible, but prefer smaller adjustments.
            return height.saturating_sub(used - height);
        }
        if forced { height } else { used }
    }

    // Height is the space *below the first baseline* after reserving
    // repeated table headers, footnotes and first-page credits. On a last
    // page (or an explicit page break), fill absorbs any positive slack.
    pub(in super::super) fn fit(&self, rows: &mut [Row], first: usize, height: u64, forced: bool) {
        let last = rows.last().unwrap();
        let used = last.baseline - rows[0].baseline + last.down;
        let shrink = used > height;
        if used == height || (forced && !shrink) {
            return;
        }
        let weight = |f: Flex| if shrink { f.minus } else { f.plus };
        let total = weight(self.range(first, first + rows.len()));
        if total == 0 {
            return;
        }
        let delta = used.abs_diff(height);
        debug_assert!(!shrink || delta <= total);
        for (i, row) in rows.iter_mut().enumerate().skip(1) {
            let part = weight(self.range(first, first + i + 1));
            let offset = (u128::from(delta) * u128::from(part) / u128::from(total)) as u64;
            if shrink {
                row.baseline -= offset;
            } else {
                row.baseline += offset;
            }
        }
    }
}
