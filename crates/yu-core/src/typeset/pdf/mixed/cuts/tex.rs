//! Page-local break selection for a vertical list. Compare the feasible
//! breaks on the current sheet, then ship it at the last minimum before
//! overflow (tex.web, "Consider the legality of breaking here").
//! The ordinary Yumark search can instead optimize over the whole suffix.
use super::super::{ArticleSkip, tex_cost::page_cost, tex_pitch};
use super::{PageStyle, Paragraph, Row, ams::Skips, insertion, pagination, top_skip};

// TeX carries the last box's depth separately from page_total. Only
// the part exceeding \maxdepth consumes any of the remaining height.
pub(super) fn allowed_depth(last: &Row, style: PageStyle, ps: &[Paragraph]) -> u64 {
    if style == PageStyle::AmsArticle && last.table.is_none() {
        // amsmath ends an alignment row with a penalty and zero glue
        // before \postdisplaypenalty. Even zero glue transfers the full
        // depth into page_total. A boxed equation has no such glue.
        if ps.get(last.paragraph).is_some_and(|p| {
            matches!(
                p.article_skip,
                ArticleSkip::Alignment | ArticleSkip::AlignmentRow
            )
        }) {
            return 0;
        }
        last.down.min(tex_pitch(4_000))
    } else {
        0
    }
}

#[test]
fn alignment_glue_consumes_depth_before_the_display_break() {
    let mut p = Paragraph::default();
    p.display_math = true;
    let row = super::super::tests::row(tex_pitch(7_000), tex_pitch(4_100));
    let depth = |p: &Paragraph| allowed_depth(&row, PageStyle::AmsArticle, std::slice::from_ref(p));
    assert_eq!(depth(&p), tex_pitch(4_000));
    for kind in [ArticleSkip::Alignment, ArticleSkip::AlignmentRow] {
        p.article_skip = kind;
        assert_eq!(depth(&p), 0);
    }
}

fn penalty(rows: &[Row], ps: &[Paragraph], first: usize, end: usize, ams: bool) -> Option<i32> {
    let last = &rows[end - 1];
    let next = &rows[end];
    if next.locked || next.table.as_ref().is_some_and(|t| t.continuation) {
        return None;
    }
    if next.table.is_some() || last.table.is_some() {
        // The table builder marks every indivisible row boundary
        // and any header that must stay with its first data row.
        return Some(0);
    }
    let p = &ps[next.paragraph];
    if next.paragraph == last.paragraph {
        // The first and last boundary already carry the author's
        // penalties. Reject an isolated middle line and keep the AMS
        // abstract together as a single vtop.
        if end == first + 1 && first > 0 && rows[first - 1].paragraph == last.paragraph
            || ams && p.article_summary
        {
            return None;
        }
        return Some(next.page_penalty);
    }
    if ams
        && (p.article_skip == ArticleSkip::AlignmentRow
            || p.display_math && !ps[last.paragraph].display_math)
    {
        return None;
    }
    if ams {
        // \endlist inserts its penalty before any following address
        // or paragraph. An email itself must stay with its address.
        if ps[last.paragraph].article_skip == ArticleSkip::BibliographyItem
            && matches!(
                p.article_skip,
                ArticleSkip::Address | ArticleSkip::Email | ArticleSkip::Fixed
            )
        {
            return Some(-51);
        }
        if p.article_skip == ArticleSkip::Email {
            return None;
        }
    }
    Some(match p.article_skip {
        ArticleSkip::Section
        | ArticleSkip::Minor
        | ArticleSkip::Contents
        | ArticleSkip::TocEntry => -300,
        ArticleSkip::Theorem | ArticleSkip::Proof | ArticleSkip::BibliographyItem => -51,
        _ if p.heading.is_some() => -300,
        _ if matches!(p.article_after, ArticleSkip::Theorem | ArticleSkip::Proof) => -51,
        _ if p.article_list.is_some() && p.item.is_some()
            || ps[last.paragraph]
                .article_list
                .as_ref()
                .is_some_and(|v| v.last) =>
        {
            -51
        }
        _ => 0,
    })
}

pub(in super::super) fn paginate(
    rows: &[Row],
    ps: &[Paragraph],
    height: u64,
    style: PageStyle,
    starts: &[usize],
    requests: &[(usize, u64)],
    glue: &Skips,
) -> Option<pagination::Layout> {
    let ams = style == PageStyle::AmsArticle;
    let mut first = 0;
    let mut lines = Vec::new();
    // Favouring an early break can cause the same stretch to be
    // scanned again. Bound the work even on degenerate zero-height
    // input. Return to the global search on unsupported constraints.
    let mut budget = rows.len().saturating_mul(16).max(4096);
    #[cfg(feature = "layout-trace")]
    let mut trace = super::super::layout_trace::PageSearch::new(ams);
    while first < rows.len() {
        let start = &rows[first];
        let repeat = start
            .table
            .as_ref()
            .and_then(|cell| cell.repeat)
            .map_or(0, |h| h.height);
        let top = top_skip(start, style).checked_add(repeat)?;
        let mut request = requests.partition_point(|&(at, _)| at <= first);
        let stop = starts
            .get(starts.partition_point(|&k| k <= first))
            .copied()
            .unwrap_or(rows.len());
        let mut best = None;
        let mut least = i32::MAX;
        for end in first + 1..=stop {
            budget = budget.checked_sub(1)?;
            let last = &rows[end - 1];
            let notes = insertion(rows, first, last);
            let goal = glue.goals.sheet(height, first, end).0.checked_sub(notes);
            let line = top + (last.baseline - start.baseline) + last.down;
            let listed = line - allowed_depth(last, style, ps);
            let closing = end == rows.len() && glue.closing > 0;
            let total = if closing {
                line + glue.closing
            } else if ams && let Some(tail) = super::ams::float_tail(rows, ps, end) {
                line + tail
            } else {
                listed
            };
            // A need-lines request can end this sheet, but never
            // reserves space above the first row of the next one.
            let mut forced = end == stop;
            if let Some(&(at, room)) = requests.get(request)
                && at == end
            {
                forced |= goal.is_none_or(|v| total.saturating_add(room) > v);
                request += 1;
            }
            let penalty = if forced {
                if rows
                    .get(end)
                    .is_some_and(|r| r.locked || r.table.as_ref().is_some_and(|t| t.continuation))
                {
                    return None;
                }
                Some(-10_000)
            } else {
                penalty(rows, ps, first, end, ams)
            };
            let (mut stretch, shrink) = glue.flex(first, end);
            if ams && last.note_rule.0 as usize > first {
                stretch += tex_pitch(11_000);
            }
            let mut consider = |total, penalty: Option<i32>| {
                let fits = goal
                    .is_some_and(|target| top <= target && total <= target.saturating_add(shrink));
                let cost = penalty.zip(goal).filter(|_| fits).map(|(penalty, target)| {
                    if forced && penalty == -10_000 {
                        penalty
                    } else {
                        page_cost(total, target, stretch, shrink, penalty)
                    }
                });
                #[cfg(feature = "layout-trace")]
                trace.consider(
                    first,
                    end,
                    last.paragraph,
                    total,
                    goal,
                    stretch,
                    shrink,
                    penalty,
                    cost,
                );
                if let Some(cost) = cost
                    && cost <= least
                {
                    least = cost;
                    best = Some(end);
                }
                fits
            };
            // The list ends at \@endparpenalty, before \topsep and
            // \vfil transfer the last depth into the page total. Both
            // cuts have the same line count but may fit differently.
            if ams && closing && ps[last.paragraph].article_skip == ArticleSkip::BibliographyItem {
                consider(listed, Some(-51));
            }
            let fits = consider(total, penalty);
            if forced || !fits && penalty.is_some() {
                break;
            }
        }
        let end = best?;
        #[cfg(feature = "layout-trace")]
        trace.choose(end, least);
        lines.push(u32::try_from(end - first).ok()?);
        first = end;
    }
    Some(pagination::Layout {
        lines,
        squared_slack: 0,
    })
}
