//! Vertical glue in an AMS article. The natural baseline chain is shared
//! by all candidate pages. Prefix sums let the page breaker test flexible
//! skips without remeasuring a paragraph or moving any ink.
use super::super::{ArticleSkip, NonZeroU32, Paragraph, Row, tex_pitch};

// amsart places the author list 30pt below the title. The abstract
// is a vtop, so the reference point 20pt below the preceding baseline
// is its top. Its list topsep is one half of a medskip, at \Small.
// \@maketitle resets the depth after that vtop and leaves 34pt to the
// body baseline, in addition to any section or paragraph skip. Reserve
// these distances once, separately from the flexible class skips.
fn front_matter(row: &mut Row, p: &Paragraph, prev: &Paragraph, depth: u64, lead: u64) {
    let topsep = |pitch: u64| (7 * pitch + 20) / 40;
    let notes = |p: &Paragraph| p.line_pitch.map_or(lead, |v| u64::from(v.get()));
    let advance = match p.article_skip {
        ArticleSkip::Author => tex_pitch(30_000),
        ArticleSkip::Abstract => tex_pitch(20_000) + topsep(notes(p)) + row.up,
        _ if prev.article_skip == ArticleSkip::Abstract => {
            tex_pitch(34_000) + topsep(notes(prev)) + depth
        }
        _ if prev.article_title || prev.article_skip == ArticleSkip::Author => {
            tex_pitch(34_000) + topsep(lead)
        }
        _ => return,
    };
    let pitch = row.pitch.map_or(lead, |v| u64::from(v.get()));
    if advance > pitch {
        row.pitch = NonZeroU32::new(u32::try_from(advance).unwrap_or(u32::MAX));
    }
}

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
        // The stream rounds to whole TeX points *before* conversion
        // to PDF units. In particular, half of 13pt is encoded as 7,
        // even though half of its PDF pitch is less than 6.5bp.
        let nominal = (lead * 7227 + 3_600_000) / 7_200_000;
        let half = 1000 * nominal.div_ceil(2);
        let big = 1000 * ((7 * nominal + 5) / 10);
        let mut sums = Vec::with_capacity(rows.len());
        let mut sum = Flex::default();
        let mut previous = None;
        let mut depth = 0;
        for row in rows {
            let p = &paragraphs[row.paragraph];
            let before = row.before;
            if before > 0 && row.table.is_none() && previous != Some(row.paragraph) {
                let display =
                    p.display_math || previous.is_some_and(|i: usize| paragraphs[i].display_math);
                // The document stream rounds paragraph gaps to points.
                // An explicit larger skip or a front-matter gap wins and
                // must not acquire the elasticity of a class default.
                let (natural, plus, minus) = match p.article_skip {
                    ArticleSkip::Section if before == big => (7 * lead / 10, lead, 0),
                    ArticleSkip::Minor if before == half => (lead / 2, 7 * lead / 10, 0),
                    ArticleSkip::Theorem if before == half => (lead / 2, lead / 5, lead / 5),
                    ArticleSkip::Proof if before == half => (lead / 2, lead / 2, 0),
                    ArticleSkip::Fixed
                        if before == half
                            && previous.is_some_and(|i| {
                                paragraphs[i].article_skip == ArticleSkip::Section
                            }) =>
                    {
                        (lead / 2, 0, 0)
                    }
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
            if let Some(i) = previous
                && i != row.paragraph
                && row.table.is_none()
            {
                front_matter(row, p, &paragraphs[i], depth, lead);
            }
            sums.push(sum);
            previous = Some(row.paragraph);
            depth = row.down;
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

    #[cfg(feature = "layout-trace")]
    pub(in super::super) fn trace_breaks(
        &self,
        rows: &[Row],
        first: usize,
        end: usize,
        top: u64,
        height: u64,
    ) {
        use super::super::layout_trace;
        if !layout_trace::enabled() {
            return;
        }
        let bp = |n: u64| n as f64 / 1000.;
        for j in first + 1..=rows.len() {
            let last = &rows[j - 1];
            let space = self.range(first, j);
            let goal = height.saturating_sub(super::insertion(rows, first, last));
            let total = top + (last.baseline - rows[first].baseline) + last.down;
            layout_trace::record(serde_json::json!({
                "kind": "candidate", "first": first, "end": j, "chosen": j == end,
                "paragraph": last.paragraph, "total": bp(total), "goal": bp(goal),
                "stretch": bp(space.plus), "shrink": bp(space.minus),
                "locked": rows.get(j).is_some_and(|r| r.locked),
            }));
            if j > end && total > goal + space.minus {
                break;
            }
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
