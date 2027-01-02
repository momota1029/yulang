//! Vertical glue in an AMS article. The natural baseline chain is shared
//! by all candidate pages. Prefix sums let the page breaker test flexible
//! skips without remeasuring a paragraph or moving any ink.
use super::super::{ArticleSkip, NonZeroU32, Paragraph, Row, book::FloatSettings, tex_pitch};

// amsart's display skip and its stretch are both .35 baselines.
pub(super) fn medium_skip(pitch: u64) -> u64 {
    (7 * pitch + 10) / 20
}

// At 12pt, topskip + 41 baselines is exactly the AMS frame (584pt).
// Rounding each 14pt step to 13.948bp independently loses a whole
// line. Round the accumulated pitch and keep explicit local pitches.
pub(super) fn distribute_pitch(rows: &mut [Row], pitch: f32, leading: NonZeroU32) {
    let delta = f64::from(pitch) * 1000. - f64::from(leading.get());
    let mut remainder = 0.;
    for row in rows.iter_mut().skip(1) {
        if row.pitch.is_some() || row.table.is_some() {
            continue;
        }
        remainder += delta;
        let offset = remainder.round();
        if offset != 0. {
            row.pitch = NonZeroU32::new(leading.get().saturating_add_signed(offset as i32));
            remainder -= offset;
        }
    }
}

// float.sty's [H] bypasses the placement code which normally sets
// amsart's figure flag in \@tempcnta. Its caption gets the table skip.
fn caption_below(p: &Paragraph) -> Option<u32> {
    match p.article_skip {
        ArticleSkip::TableCaption(style) => Some(style.below),
        ArticleSkip::FigureCaption(style) if p.composition.float_here => Some(style.below),
        _ => None,
    }
}

// At a page cut after a caption LaTeX has already boxed the float.
// Charge its full depth and the internal skip below the caption. On a
// continuous page both are already in the following row's baseline.
pub(super) fn float_tail(rows: &[Row], ps: &[Paragraph], end: usize) -> Option<u64> {
    let i = rows[end - 1].paragraph;
    let p = &ps[i];
    (p.composition.float_end
        && p.article_skip.caption()
        && rows.get(end).is_none_or(|row| row.paragraph != i))
    .then(|| tex_pitch(u64::from(caption_below(p).unwrap_or_default())))
}

// Protect a float as a unit only after measuring the complete box. An
// oversized tabular must retain the page cuts chosen by the row builder.
pub(super) fn keep_floats(
    paragraphs: &[Paragraph],
    rows: &mut [Row],
    metrics: super::Metrics,
) -> Result<(), super::Error> {
    let mut first = None;
    let mut standalone = false;
    for i in 0..rows.len() {
        let index = rows[i].paragraph;
        let style = &paragraphs[index].composition;
        if i == 0 || rows[i - 1].paragraph != index {
            standalone =
                first.is_none() && !style.float_start && paragraphs[index].article_skip.caption();
            if style.float_start || standalone {
                first = Some(i);
            }
        }
        if (style.float_end || standalone)
            && rows.get(i + 1).is_none_or(|next| next.paragraph != index)
            && let Some(start) = first.take()
        {
            let group = &mut rows[start..=i];
            super::chain(group, metrics.height, metrics.leading, metrics.gap)?;
            let last = &group[group.len() - 1];
            let height = last.baseline - group[0].baseline
                + group[0].up
                + last.down
                + float_tail(group, paragraphs, group.len()).unwrap_or_default();
            if height <= u64::from(metrics.height.get()) {
                for row in &mut group[1..] {
                    row.locked = true;
                }
            }
        }
    }
    Ok(())
}

#[test]
fn an_oversized_float_keeps_the_tables_own_breaks() {
    use super::super::tests::{n, row};
    let mut ps: [Paragraph; 4] = std::array::from_fn(|_| Paragraph::default());
    ps[0].composition.float_start = true;
    ps[3].composition.float_end = true;
    for (height, fits) in [(45, true), (44, false)] {
        let mut rows: [Row; 4] = std::array::from_fn(|i| {
            let mut r = row(7, 2);
            r.paragraph = i;
            r
        });
        rows[2].locked = true;
        keep_floats(
            &ps,
            &mut rows,
            super::Metrics {
                height: n(height),
                leading: n(12),
                gap: 0,
            },
        )
        .unwrap();
        assert_eq!(rows.map(|r| r.locked), [false, fits, true, fits]);
    }
}

#[test]
fn a_page_break_before_an_in_place_table_measures_the_whole_box_for_topskip() {
    use super::super::tests::{n, row};
    let mut ps: [Paragraph; 3] = std::array::from_fn(|_| Paragraph::default());
    ps[1].composition.float_start = true;
    ps[1].composition.float_here = true;
    ps[2].composition.float_end = true;
    ps[2].composition.float_here = true;
    ps[2].article_skip = ArticleSkip::TableCaption(Default::default());
    // A 9pt table starts with a 7.7pt strut and a 0.4pt rule.
    let mut rows = [
        row(tex_pitch(7_000), tex_pitch(2_000)),
        row(tex_pitch(8_100), tex_pitch(3_300)),
        row(tex_pitch(7_000), tex_pitch(2_000)),
    ];
    rows[1].paragraph = 1;
    rows[1].table.get_or_insert_with(Default::default).first = true;
    rows[2].paragraph = 2;
    let pitch = tex_pitch(12_000);
    Skips::measure(
        &ps,
        &mut rows,
        n(pitch as u32),
        pitch,
        &[0; 3],
        FloatSettings::default(),
        super::Goals::default(),
    );
    let top = |i: usize| super::top_skip(&rows[i], super::PageStyle::AmsArticle);
    assert_eq!(top(0), tex_pitch(10_000));
    assert_eq!(top(1), rows[1].up);
    // When the table fits on the current page, keep intextsep and lineskip.
    assert_eq!(rows[1].before, tex_pitch(12_000) + tex_pitch(1_000));
}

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
        _ if p.article_summary => 0,
        _ if prev.article_summary => tex_pitch(34_000) + topsep(notes(prev)) + depth,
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
    pub(super) closing: u64,
    pub(super) goals: super::Goals,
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
        displays: &[u8],
        floats: FloatSettings,
        goals: super::Goals,
    ) -> Self {
        let lead = u64::from(leading.get());
        let medium = medium_skip(lead);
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
        let mut outer_depth = None;
        let mut at_top = false;
        let mut tabular = false;
        let count = rows.len();
        let mut rows = rows.iter_mut().peekable();
        while let Some(row) = rows.next() {
            // A placement trial may have changed the neighboring box.
            row.exact_gap = false;
            row.top_padding = None;
            let prior = sum;
            let p = &paragraphs[row.paragraph];
            let before = row.before;
            if row.table.is_none() && previous != Some(row.paragraph) {
                let display = u64::from(displays[row.paragraph]);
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
                // At \if@nobreak, amsart's deferred theorem head and
                // LaTeX's first \item (also in proof) use \@nbitem.
                // There is no new \topsep. The section's fixed skip
                // survives even if the theorem glue has the same width.
                let at = count - rows.len() - 1;
                let insertion = at > 0 && goals.between(at - 1, at);
                let after_head = !insertion
                    && previous.is_some_and(|i| {
                        let head = &paragraphs[i];
                        head.keep_next && head.article_skip == ArticleSkip::Section
                    });
                let incoming = match p.article_skip {
                    // \@setaddresses uses \footnotesize and explicitly
                    // inserts \nobreak. Its \bigskipamount therefore adds
                    // to the preceding list's \topsep instead of replacing it.
                    ArticleSkip::Address | ArticleSkip::Email => {
                        row.pitch = p.line_pitch;
                        let mut gap = if p.article_skip == ArticleSkip::Address {
                            7 * u64::from(p.line_pitch.unwrap_or(leading).get()) / 10
                        } else {
                            0
                        };
                        if let Some(prev) = previous.map(|i| &paragraphs[i])
                            && prev.article_skip == ArticleSkip::BibliographyItem
                        {
                            gap += 7 * u64::from(prev.line_pitch.unwrap_or(leading).get()) / 40;
                        }
                        (gap, gap, 0)
                    }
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
                    ArticleSkip::Theorem | ArticleSkip::Proof
                        if after_head && before <= half.max(6_000) =>
                    {
                        (class_pitch / 2, 0, 0)
                    }
                    ArticleSkip::Theorem if before == half.max(rounded) => theorem,
                    ArticleSkip::Proof if before == 6_000.max(rounded) => proof,
                    _ if p.display_math
                        && (after_head
                            || outgoing.0 != 0
                            || p.article_paragraph_start && previous.is_some()) =>
                    {
                        // A display opens a paragraph at an explicit
                        // break or after a section, theorem or proof.
                        // Statements contribute their own skip below.
                        // The empty first line has no height or depth.
                        // It still takes an interline skip on each side.
                        let first = lead.saturating_sub(depth).max(tex_pitch(1000));
                        let pitch = row.pitch.map_or(lead, |v| u64::from(v.get()));
                        let second = pitch.saturating_sub(row.up).max(tex_pitch(1000));
                        let above = if p.left_label
                            || p.composition.ams_first
                            || p.article_skip == ArticleSkip::Alignment
                        {
                            // A preceding display's skip is already in
                            // before. Only the new above skip goes here.
                            display.min(1) * medium
                        } else {
                            0
                        };
                        row.exact_gap = true;
                        let head = if outgoing.0 != 0 {
                            0
                        } else if after_head && before <= half {
                            class_pitch / 2
                        } else {
                            before
                        };
                        (head + first + second + above, display * medium, 0)
                    }
                    _ if display != 0 && p.article_summary => (before, 0, 0),
                    _ if display != 0 => (before, display * medium, 0),
                    ArticleSkip::Fixed if before == rounded => outgoing,
                    ArticleSkip::Fixed | ArticleSkip::BibliographyItem
                        if before == half
                            && previous.is_some_and(|i| {
                                paragraphs[i].article_skip == ArticleSkip::Section
                            }) =>
                    {
                        (class_pitch / 2, 0, 0)
                    }
                    _ => (before, 0, 0),
                };
                // The empty line before a display, a color change or an
                // \enlargethispage insertion hides the previous \lastskip.
                // The next \addvspace must retain both gaps.
                let mut skip = if outgoing.0 != 0
                    && (p.display_math
                        || p.article_separate_skips
                        || insertion && p.article_skip == ArticleSkip::Section)
                {
                    (
                        outgoing.0 + incoming.0,
                        outgoing.1 + incoming.1,
                        outgoing.2 + incoming.2,
                    )
                } else if outgoing.0 > 0 && outgoing.0 >= incoming.0 {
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
                    && !after_head
                    && list.before.0 > skip.0
                {
                    skip = (list.before.0, list.before.1, 0);
                }
                // amsart sets the outer trivlist skip to \smallskipamount,
                // half of \medskipamount with the same stretch.
                if !after_head
                    && medium / 2 > skip.0
                    && previous.is_some_and(|i| p.flush_boundary(&paragraphs[i]))
                {
                    skip = (medium / 2, medium / 2, 0);
                }
                let (natural, plus, minus) = skip;
                if at == 0 && p.display_math && row.paragraph == 0 {
                    // In vertical mode the display starts after an
                    // empty text line. That box receives \topskip.
                    // A tall formula triggers \lineskip as usual.
                    let pitch = u64::from(row.pitch.unwrap_or(leading).get());
                    let gap = pitch.checked_sub(row.up).unwrap_or_else(|| tex_pitch(1000));
                    let head = tex_pitch(10_000) + gap + natural;
                    row.top_padding = Some(u32::try_from(head).unwrap_or(u32::MAX));
                }
                row.before = natural;
                sum.plus += plus;
                sum.minus += minus;
            }
            // The outer vertical list retains its \prevdepth across
            // consecutive floats. Inside each box amsart adds the rigid
            // caption length *and* the ordinary interline glue.
            if previous != Some(row.paragraph)
                && row
                    .table
                    .as_ref()
                    .is_none_or(|cell| (cell.first || cell.paths.is_some()) && !cell.continuation)
            {
                let prev = previous.map(|i| &paragraphs[i]);
                let entered = p.composition.float_start;
                let left = prev.is_some_and(|v| v.composition.float_end);
                let below = prev.and_then(caption_below);
                let above = match p.article_skip {
                    ArticleSkip::FigureCaption(style) => Some(if p.composition.float_here {
                        0
                    } else {
                        style.above
                    }),
                    _ => None,
                };
                let after_table = tabular && !left && p.article_skip.caption();
                if entered && (previous.is_none() || row.top_float || p.composition.float_here) {
                    // TeX measures the entire vbox against \topskip,
                    // including the internal space above a figure caption
                    // or below a table caption. A top float is outside
                    // that text column and has no topskip of its own.
                    // A break before an [H] box can start a later page
                    // with a tabular whose first row alone is below 10pt.
                    let mut head = tex_pitch(u64::from(above.unwrap_or_default()));
                    if !row.top_float
                        && p.composition.float_end
                        && rows
                            .peek()
                            .is_none_or(|next| next.paragraph != row.paragraph)
                    {
                        let tail = caption_below(p).unwrap_or_default();
                        let height = head + row.up + row.down + tex_pitch(u64::from(tail));
                        head += tex_pitch(10_000).saturating_sub(height);
                    }
                    row.top_padding = Some(head as u32);
                }
                if left && at_top && (!entered || row.top_float) {
                    // LaTeX builds a separate text column below the top
                    // box. Its first line gets a fresh topskip, not the
                    // preceding paragraph's depth or interline glue.
                    sum = prior;
                    let gap = if row.top_float {
                        tex_pitch(u64::from(floats.between.unwrap_or(12_000)))
                            + u64::from(row.top_padding.unwrap_or(0))
                    } else {
                        let top = super::top_skip(row, super::PageStyle::AmsArticle);
                        tex_pitch(u64::from(floats.text_float.unwrap_or(15_000))) + top - row.up
                    };
                    let tail = tex_pitch(u64::from(below.unwrap_or_default()));
                    row.before = gap + tail;
                    row.exact_gap = true;
                    row.pitch = NonZeroU32::new(1);
                    outer_depth = None;
                    at_top = row.top_float;
                } else if entered || left || above.is_some() || below.is_some() || after_table {
                    let sides = u64::from(entered) + u64::from(left);
                    row.before += tex_pitch(u64::from(floats.in_text.unwrap_or(12_000))) * sides;
                    for gap in [above, below].into_iter().flatten() {
                        row.before += tex_pitch(u64::from(gap));
                    }
                    if floats.in_text.is_none() {
                        sum.plus += tex_pitch(6_000) * sides;
                        sum.minus += tex_pitch(4_000) * sides;
                    }
                    let interline = |previous: u64| {
                        u64::from(row.pitch.unwrap_or(leading).get())
                            .checked_sub(previous + row.up)
                            .unwrap_or_else(|| tex_pitch(1000))
                    };
                    let glue = if entered {
                        at_top = row.top_float;
                        if p.composition.float_here {
                            // float.sty's \float@endH contributes an
                            // ordinary tall box. The final \vskip\z@skip
                            // in \@endfloatbox leaves it with depth zero.
                            outer_depth = Some(0);
                            tex_pitch(1000)
                        } else {
                            // An in-text insertion before the first
                            // paragraph leaves \prevdepth unset.
                            if previous.is_some() && !left {
                                outer_depth = Some(depth);
                            }
                            0
                        }
                    } else if left {
                        outer_depth.take().map_or(0, interline)
                    } else if after_table
                        || row.table.is_some()
                        || rows
                            .peek()
                            .is_some_and(|next| next.paragraph == row.paragraph)
                    {
                        // A multi-line caption is a vbox whose reference
                        // is its last baseline. A tall tabular is centered
                        // on the math axis. Both force \lineskip.
                        tex_pitch(1000)
                    } else {
                        interline(depth)
                    };
                    row.before += glue;
                    row.exact_gap = true;
                    row.pitch = NonZeroU32::new(1);
                }
            }
            if let Some(i) = previous
                && i != row.paragraph
                && row.table.is_none()
            {
                sum.plus += front_matter(row, p, &paragraphs[i], depth, lead);
            }
            sums.push(sum);
            tabular = row
                .table
                .as_ref()
                .is_some_and(|cell| cell.paths.is_none() && cell.diagram_scale.is_none());
            previous = Some(row.paragraph);
            depth = row.down;
        }
        // With no following paragraph \@xsect still inserts its
        // half-\linespacing skip before the final forced page break.
        let closing = match previous.map(|i| &paragraphs[i]) {
            Some(p) if p.article_skip == ArticleSkip::Section => class_pitch / 2,
            // The bibliography ends a list at \footnotesize. Its
            // \topsep is .175 of that size's actual baseline skip.
            Some(p) if p.article_skip == ArticleSkip::BibliographyItem => {
                7 * u64::from(p.line_pitch.unwrap_or(leading).get()) / 40
            }
            _ => 0,
        };
        Self {
            sums,
            closing,
            goals,
        }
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
