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
fn front_matter(row: &mut Row, p: &Paragraph, prev: &Paragraph, depth: u64, lead: u64) -> u64 {
    let topsep = |pitch: u64| (7 * pitch + 20) / 40;
    let notes = |p: &Paragraph| p.line_pitch.map_or(lead, |v| u64::from(v.get()));
    let mut stretch = 0;
    let advance = match p.article_skip {
        ArticleSkip::Author => tex_pitch(30_000),
        ArticleSkip::Abstract => tex_pitch(20_000) + topsep(notes(p)) + row.up,
        _ if prev.article_skip == ArticleSkip::Abstract => {
            tex_pitch(34_000) + topsep(notes(prev)) + depth
        }
        _ if prev.article_title || prev.article_skip == ArticleSkip::Author => {
            // Without an abstract, the last trivlist leaves its stretchable
            // half-medskip in the page. With one, \@maketitle removes that
            // skip and the abstract's own topsep is boxed inside its vtop.
            stretch = topsep(lead);
            tex_pitch(34_000) + topsep(lead)
        }
        _ => return 0,
    };
    let pitch = row.pitch.map_or(lead, |v| u64::from(v.get()));
    if advance > pitch {
        row.pitch = NonZeroU32::new(u32::try_from(advance).unwrap_or(u32::MAX));
    }
    stretch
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
        class_pitch: u64,
    ) -> Self {
        let lead = u64::from(leading.get());
        let medium = 7 * lead / 20;
        // The stream rounds to whole TeX points *before* conversion
        // to PDF units. In particular, half of 13pt is encoded as 7,
        // even though half of its PDF pitch is less than 6.5bp.
        // Test the halfway mark on the same grid. Converting 12.5pt
        // back from 12.453bp first would round the stream down to 12.
        let whole = lead * 7227 / 7_200_000;
        let nominal = whole + u64::from(lead >= tex_pitch(whole * 1000 + 500));
        let half = 1000 * nominal.div_ceil(2);
        let big = 1000 * ((7 * nominal + 5) / 10);
        // Round half-millibp up. At 10pt a 12pt baseline is 11955
        // units, so its half must tie a proof's 6pt (5978 units).
        let theorem = (lead.div_ceil(2), lead / 5, lead / 5);
        let proof = (tex_pitch(6_000), tex_pitch(6_000), 0);
        let mut sums = Vec::with_capacity(rows.len());
        let mut sum = Flex::default();
        let mut previous = None;
        let mut depth = 0;
        for row in rows {
            let p = &paragraphs[row.paragraph];
            let before = row.before;
            if row.table.is_none() && previous != Some(row.paragraph) {
                let display =
                    p.display_math || previous.is_some_and(|i: usize| paragraphs[i].display_math);
                // The document stream rounds paragraph gaps to points.
                // An explicit larger skip or a front-matter gap wins and
                // must not acquire the elasticity of a class default.
                // LaTeX's \addvspace compares just the natural lengths.
                // If they tie it retains the *earlier* skip, including
                // that skip's stretch and shrink. A proof always uses
                // 6pt plus 6pt, independent of size and linespread.
                let (outgoing, rounded) = match p.article_after {
                    ArticleSkip::Theorem => (theorem, half),
                    ArticleSkip::Proof => (proof, 6_000),
                    _ => ((0, 0, 0), 0),
                };
                let incoming = match p.article_skip {
                    // The contents have their own heading and final
                    // \addvspace, and a zero skip between entries.
                    ArticleSkip::Contents if before == nominal * 1000 => {
                        (class_pitch, class_pitch, 0)
                    }
                    ArticleSkip::TocEntry if before == half => (class_pitch / 2, 0, 0),
                    _ if before == 32_000
                        && previous.is_some_and(|i| {
                            paragraphs[i].article_skip == ArticleSkip::TocEntry
                        }) =>
                    {
                        (tex_pitch(32_000), tex_pitch(14_000), 0)
                    }
                    // amsart captures \linespacing when the point-size
                    // option is loaded. Later \linespread changes the
                    // baseline and theorem skips, not \section's glue.
                    ArticleSkip::Section if before == big.max(rounded) => {
                        (7 * class_pitch / 10, class_pitch, 0)
                    }
                    ArticleSkip::Minor if before == half.max(rounded) => {
                        (class_pitch.div_ceil(2), 7 * class_pitch / 10, 0)
                    }
                    ArticleSkip::Theorem if before == half.max(rounded) => theorem,
                    ArticleSkip::Proof if before == 6_000.max(rounded) => proof,
                    ArticleSkip::Fixed if before == rounded => outgoing,
                    ArticleSkip::Fixed
                        if before == half
                            && previous.is_some_and(|i| {
                                paragraphs[i].article_skip == ArticleSkip::Section
                            }) =>
                    {
                        (class_pitch / 2, 0, 0)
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
                let mut skip = if outgoing.0 >= incoming.0 {
                    outgoing
                } else {
                    incoming
                };
                if let Some(list) = previous.and_then(|i| paragraphs[i].article_list.as_ref())
                    && list.after.0 > skip.0
                {
                    skip = (list.after.0, list.after.1, 0);
                }
                if let Some(list) = &p.article_list
                    && list.before.0 > skip.0
                {
                    skip = (list.before.0, list.before.1, 0);
                }
                let (natural, plus, minus) = skip;
                row.before = natural;
                sum.plus += plus;
                sum.minus += minus;
            }
            if let Some(i) = previous
                && i != row.paragraph
                && row.table.is_none()
            {
                sum.plus += front_matter(row, p, &paragraphs[i], depth, lead);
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

    pub(super) fn flex(&self, first: usize, end: usize) -> (u64, u64) {
        if self.is_empty() {
            return (0, 0);
        }
        let space = self.range(first, end);
        (space.plus, space.minus)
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
