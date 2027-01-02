//! Optional bottom material belongs to one body line. Prefix sums keep
//! the cost of testing a page independent of the number of attachments.
use super::book::{Book, BreakAlgorithm, PageStyle, ParagraphPenalties};
use super::{Error, NonZeroU32, Paragraph, Row, pagination, runs::Shaped, typeset};
use std::ops::Range;
pub(super) mod ams;
mod floats;
mod goals;
pub(super) use goals::Goals;
pub(super) mod tex;

#[derive(Clone, Copy)]
pub(super) struct Metrics {
    pub height: NonZeroU32,
    pub leading: NonZeroU32,
    pub gap: u32,
}

// Each line pays at most one club and one widow cost. A displayed
// equation substitutes its own widow cost. Keep prohibitions binding
// even if another register favours this particular boundary.
pub(super) fn paragraph_costs(
    rows: &mut [Row],
    costs: impl Fn(usize) -> ParagraphPenalties,
    display: impl Fn(usize) -> bool,
) {
    for at in 1..rows.len() {
        let p = rows[at].paragraph;
        if rows[at - 1].paragraph != p || rows[at].locked || rows[at].table.is_some() {
            continue;
        }
        let costs = costs(p);
        let club = if at == 1 || rows[at - 2].paragraph != p {
            costs.club
        } else {
            0
        };
        let widow = match rows.get(at + 1) {
            Some(next) if next.paragraph == p => 0,
            Some(next) if display(next.paragraph) => costs.display_widow,
            _ => costs.widow,
        };
        let row = &mut rows[at];
        row.page_penalty += club + widow;
        row.locked = club >= 10_000 || widow >= 10_000 || row.page_penalty >= 10_000;
    }
}

pub(super) fn place(
    paragraphs: &[Paragraph],
    shaped: &[Shaped],
    ranges: &[Range<usize>],
    rows: &mut Vec<Row>,
    lengths: &[NonZeroU32],
    metrics: Metrics,
    book: &Book,
    mut repeat_budget: usize,
) -> Result<Vec<u32>, Error> {
    let Metrics {
        height,
        leading,
        gap,
    } = metrics;
    let columns = book.columns;
    let body = lengths.len();
    if columns.is_some_and(|c| c.start > body) {
        return Err(Error::Geometry);
    }
    if body == 0 || paragraphs[body - 1].keep_next {
        return Err(typeset::Error::NoPagination.into());
    }
    // Table preparation has already measured the complete box. Each cell
    // starts a paragraph, but only an unlocked row boundary is a page cut
    // (longtable or a tabular taller than the page).
    for i in 1..body {
        let first = &mut rows[ranges[i].start];
        let previous = &paragraphs[i - 1];
        let keep = previous.keep_next
            || (previous.article_skip.caption() && !previous.composition.float_end);
        first.locked = (keep && !paragraphs[i].composition.starts_page())
            || (first.locked && first.table.is_some());
    }
    let n = ranges[body - 1].end;
    let mut attached = vec![Vec::new(); if n == rows.len() { 0 } else { n }];
    for i in body..paragraphs.len() {
        let (parent, byte) = paragraphs[i].bottom_at.ok_or(Error::Geometry)?;
        if parent >= body {
            return Err(Error::Geometry);
        }
        let glyph = shaped[parent]
            .glyphs
            .boundary(byte)
            .ok_or(Error::Geometry)?;
        let area = ranges[parent].clone();
        let r = area.start + rows[area].partition_point(|r| r.glyphs.end <= glyph);
        if r >= ranges[parent].end || !rows[r].glyphs.contains(&glyph) {
            return Err(Error::Furniture(
                "bottom material has no visible anchor".into(),
            ));
        }
        let prior = rows[r].extra;
        let part = &mut rows[ranges[i].clone()];
        let marked = note_style(&paragraphs[i]);
        chain(
            part,
            height,
            leading,
            if marked.is_some() { 0 } else { gap },
        )?;
        let first = &part[0];
        let last = part.last().ok_or(Error::Geometry)?;
        let mut space = first.before.max(u64::from(gap));
        let mut depth = last.down;
        if let Some(style) = marked {
            let (up, down) = style.insertion_strut(part.len() == 1);
            space = up.saturating_sub(first.up);
            depth = depth.max(down);
        }
        let extent = space + first.up + last.baseline + depth;
        let shift = prior + space + first.up;
        rows[r].extra = rows[r].extra.checked_add(extent).ok_or(Error::Overflow)?;
        if let Some(style) = marked {
            rows[r].note_rule = (
                u32::try_from(r + 1).map_err(|_| Error::Overflow)?,
                style.skip(),
            );
        }
        attached[r].push((i, shift));
    }
    if !attached.is_empty() {
        let mut last = (0, 0);
        for row in &mut rows[..n] {
            if row.note_rule.0 != 0 {
                last = row.note_rule
            }
            row.note_rule = last;
        }
    }
    let mut glue = ams::Skips::default();
    if paragraphs[..body].iter().any(|p| p.multicol.is_some()) {
        super::multicol::compose(&mut rows[..n], paragraphs, shaped, metrics, book)?;
    }
    let policy = book.policy();
    let goals = Goals::new(book, &ranges[..body], paragraphs, leading);
    let regions = if let Some(style) = &book.composition {
        style.paginate(
            &mut rows[..n],
            paragraphs,
            shaped,
            height,
            policy.paragraphs.unwrap_or(ParagraphPenalties::LATEX),
            &goals,
        )?
    } else if let Some(c) = columns {
        let front = ranges.get(c.start).map_or(n, |r| r.start);
        let space = u64::from(c.before) * 1000;
        if paragraphs[c.start..body].iter().any(|p| p.full_width) {
            super::columns::plan_spanning(&mut rows[..n], metrics, front, space, paragraphs)?
        } else {
            super::columns::plan(&mut rows[..n], metrics, front, space)?
        }
    } else {
        let starts: Vec<_> = paragraphs[..body]
            .iter()
            .enumerate()
            .skip(1)
            .filter(|(_, p)| p.composition.starts_page())
            .map(|(i, _)| ranges[i].start)
            .collect();
        let mut floats = None;
        if book.style == PageStyle::AmsArticle {
            let displays = display_skips(paragraphs, shaped, ranges, &mut rows[..n], body, leading);
            ams::distribute_pitch(&mut rows[..n], book.settings.leading, leading);
            let class_pitch = super::tex_pitch((book.settings.size.round() as u64 + 2) * 1000);
            let defer = policy.pages == BreakAlgorithm::Tex
                && paragraphs[..body]
                    .iter()
                    .any(|p| p.composition.float_top.is_some());
            let original = defer.then(|| floats::gaps(&rows[..n]));
            glue = ams::Skips::measure(
                paragraphs,
                &mut rows[..n],
                leading,
                class_pitch,
                &displays,
                book.floats,
                goals,
            );
            ams::keep_floats(paragraphs, &mut rows[..n], metrics)?;
            if let Some(original) = original {
                floats = Some(floats::Plan {
                    original,
                    displays,
                    class_pitch,
                    metrics,
                    lengths: book.floats,
                });
            }
        } else {
            glue.goals = goals;
        }
        let requests: Vec<_> = paragraphs[..body]
            .iter()
            .enumerate()
            .skip(1)
            .filter(|(i, p)| p.composition.need_lines != 0 && !rows[ranges[*i].start].locked)
            .map(|(i, p)| {
                (
                    ranges[i].start,
                    u64::from(p.composition.need_lines) * u64::from(leading.get()),
                )
            })
            .collect();
        let edges = policy.paragraphs.unwrap_or_else(|| {
            if book.style == PageStyle::AmsArticle && policy.pages == BreakAlgorithm::Tex {
                ParagraphPenalties::AMS
            } else {
                ParagraphPenalties::PAIRS
            }
        });
        paragraph_costs(
            &mut rows[..n],
            |_| edges,
            |i| paragraphs[i].display_math && !paragraphs[i].composition.starts_page(),
        );
        let mut layout = with_starts(
            &mut rows[..n],
            lengths,
            metrics,
            book.style,
            &starts,
            &requests,
            &glue,
            paragraphs,
            policy.pages,
            if edges == ParagraphPenalties::PAIRS {
                pagination::Fragments::Pairs
            } else {
                pagination::Fragments::Priced
            },
        )?;
        if let Some(plan) = floats {
            plan.defer(
                &mut rows[..n],
                paragraphs,
                &starts,
                &requests,
                &mut glue,
                &mut layout,
            )?;
        }
        let mut end = 0;
        layout
            .lines
            .into_iter()
            .map(|len| {
                end += len as usize;
                super::columns::Region {
                    end,
                    top: 0,
                    bottom: u64::from(height.get()),
                    right: false,
                    new_page: true,
                }
            })
            .collect()
    };
    let rebuild = !attached.is_empty()
        || regions
            .iter()
            .filter_map(|region| rows.get(region.end))
            .any(|r| r.table.as_ref().is_some_and(|t| t.repeat.is_some()));
    let mut out = if rebuild {
        Vec::with_capacity(rows.len())
    } else {
        Vec::new()
    };
    let mut counts: Vec<u32> = Vec::new();
    let mut a = 0;
    for region in regions {
        let b = region.end;
        if region.new_page {
            if let Some(js) = &book.composition
                && js.blank_before(counts.len(), &paragraphs[rows[a].paragraph])
            {
                counts.push(0);
            }
            counts.push(0);
        }
        let count = counts.last_mut().ok_or(Error::Geometry)?;
        *count = count
            .checked_add(u32::try_from(b - a).map_err(|_| Error::Overflow)?)
            .ok_or(Error::Overflow)?;
        let base = rows[a].baseline;
        let mut y = region.top + top_skip(&rows[a], book.style);
        if let Some(h) = rows[a].table.as_ref().and_then(|t| t.repeat) {
            // top_line reserved this height when choosing the page break.
            // Duplicate the placed header rows, reusing their shaped text
            // and source locations. A caption is never part of the header.
            let origin = rows[h.first].baseline - rows[h.first].up;
            for line in &rows[h.first..h.end] {
                repeat_budget = repeat_budget
                    .checked_sub(line.glyphs.len().max(1))
                    .ok_or(typeset::Error::PieceLimit)?;
                let mut copy = line.clone();
                copy.baseline = region.top + (copy.baseline - origin);
                copy.right = region.right;
                out.push(copy);
                *count = count.checked_add(1).ok_or(Error::Overflow)?;
            }
            if book.composition.is_some() {
                rows[a].up = rows[a].up.checked_sub(h.height).ok_or(Error::Geometry)?;
            } else {
                y = y.checked_add(h.height).ok_or(Error::Overflow)?;
            }
        }
        let forced = b == n || paragraphs[rows[b].paragraph].composition.starts_page();
        let (bottom, compact) = glue.goals.sheet(region.bottom, a, b);
        let final_note = if !attached.is_empty() && region.bottom == u64::from(height.get()) {
            attached[a..b]
                .iter()
                .rev()
                .find_map(|v| v.last())
                .and_then(|&(i, _)| note_style(&paragraphs[i]))
        } else {
            None
        };
        let extension = bottom.saturating_sub(u64::from(height.get()));
        let margin = ((book.bottom.max(0.) * 1000.) as u64).saturating_sub(extension);
        let depth = final_note
            .map_or(0, |style| style.final_depth())
            .min(margin);
        let ragged = book.policy().ragged_bottom;
        if !glue.is_empty() {
            let bottom = bottom - insertion(rows, a, &rows[b - 1]);
            let mut room = bottom - y + tex::allowed_depth(&rows[b - 1], book.style, paragraphs);
            let mut closing = 0;
            if policy.pages == BreakAlgorithm::Tex {
                if let Some(tail) = ams::float_tail(&rows[..n], paragraphs, b) {
                    room = bottom - y;
                    closing = tail;
                } else if b == n {
                    closing = glue.closing;
                }
            }
            let end_list = closing != 0
                && paragraphs[rows[b - 1].paragraph].article_skip
                    == super::ArticleSkip::BibliographyItem
                && rows[b - 1].baseline - base + rows[b - 1].down + closing
                    > bottom - y + glue.flex(a, b).1;
            if end_list {
                // The list penalty won before the closing glue and
                // eject. Fit the remaining skips as on a normal sheet.
                closing = 0;
            }
            if closing != 0 {
                let used = rows[b - 1].baseline - base + rows[b - 1].down;
                let minimum = used.saturating_sub(glue.flex(a, b).1);
                room = (bottom - y).saturating_sub(closing).max(minimum);
            }
            if let Some(style) = final_note {
                // \skip\footins contributes 11pt of the total stretch.
                // Let it take its share between the last line and the
                // rule, without stretching the lines of a footnote.
                let used = rows[b - 1].baseline - base + rows[b - 1].down;
                let (plus, minus) = glue.flex(a, b);
                let available = (bottom - y + depth).saturating_sub(style.rule_height() + closing);
                room = if available > used {
                    used + (available - used) * plus / (plus + super::tex_pitch(11_000))
                } else {
                    available.max(used.saturating_sub(minus))
                };
            }
            // Ragged pages absorb positive slack at the bottom after
            // selecting the same cut. They still shrink an overfull list.
            // At the final \vfil TeX moves the previous depth into
            // page_total. If that makes the eject overfull even after
            // shrink, the chosen break is *before* the fill glue. The
            // natural skips on this page must then share the remainder.
            let before_fill = b == n
                && book.style == PageStyle::AmsArticle
                && policy.pages == BreakAlgorithm::Tex
                && final_note.is_none()
                && rows[b - 1].table.is_none()
                && (end_list
                    || rows[b - 1].baseline - base + rows[b - 1].down
                        > bottom - y + glue.flex(a, b).1);
            if compact {
                let used = rows[b - 1].baseline - base + rows[b - 1].down;
                room = used.saturating_sub(glue.flex(a, b).1);
            }
            glue.fit(&mut rows[a..b], a, room, (forced && !before_fill) || ragged);
        }
        for row in &mut rows[a..b] {
            row.baseline = y + (row.baseline - base);
            // A node can sit above the first label on the page. Resolve
            // signed offsets after the page origin, including its ascent,
            // is known. Reserve the full diagram only during pagination.
            if let Some(t) = row.table.as_mut() {
                if let Some(at) = &t.parallel {
                    row.baseline = row.baseline.saturating_add_signed(at.dy);
                    row.up = at.up.min(row.baseline);
                    row.down = at.down;
                    t.offset = at.relative;
                } else {
                    row.baseline = row.baseline.saturating_add_signed(t.offset);
                    if let Some((up, down)) = t.label {
                        row.up = up.min(row.baseline);
                        row.down = down;
                    }
                }
            }
            row.right = region.right;
        }
        if rebuild {
            out.extend_from_slice(&rows[a..b]);
        }
        if !attached.is_empty() {
            let last = &rows[b - 1];
            let mut top = bottom + depth - (last.extra - prefix(rows, a));
            if let Some(style) = final_note
                && book.style == PageStyle::AmsArticle
            {
                let natural =
                    last.baseline + last.down + u64::from(style.skip()) + style.rule_height();
                // \raggedbottom puts the fill below the insertion. At a
                // forced break \vfil already absorbs it above the notes.
                if ragged && !forced {
                    top = top.min(natural);
                }
                if policy.pages == BreakAlgorithm::Tex {
                    // The page builder charged the insertion but not its
                    // rule. Once shrink is exhausted, TeX preserves the
                    // minimum gap and lets the output box run long. Do
                    // not move the notes outside the physical sheet.
                    top = top.max(natural.min(top + margin.saturating_sub(depth)));
                }
            }
            for (r, notes) in attached.iter().enumerate().take(b).skip(a) {
                let offset = top + (prefix(rows, r) - prefix(rows, a));
                for &(i, shift) in notes {
                    for line in &rows[ranges[i].clone()] {
                        let mut line = line.clone();
                        line.baseline += offset + shift;
                        line.right = region.right;
                        out.push(line);
                        *count = count.checked_add(1).ok_or(Error::Overflow)?;
                    }
                }
            }
        }
        a = b;
    }
    if !out.is_empty() {
        *rows = out;
    }
    Ok(counts)
}

fn note_style(p: &Paragraph) -> Option<super::footnotes::Style> {
    p.marks
        .as_ref()
        .and_then(|m| m.body)
        .or_else(|| p.article_note.map(|_| super::footnotes::Style::ams(10)))
}

fn top_skip(row: &Row, style: PageStyle) -> u64 {
    if let Some(head) = row.top_padding {
        return row.up + u64::from(head);
    }
    if style == PageStyle::AmsArticle && !row.top_float {
        // amsart's \normaltopskip is fixed even if the author changes
        // the body size or leading. A taller box supplies its own ascent.
        row.up.max(super::tex_pitch(10_000))
    } else {
        row.up
    }
}

// amsart's medium skip is half the big skip (.7 baselines). TeX
// permits a short skip when the preceding line plus two quads ends
// before the formula starts. A left-hand label and a top-level AMS
// alignment both force normal skips. Neighbouring displays contribute
// both their below and above skips, rows within one alignment only jot.
fn display_skips(
    paragraphs: &[Paragraph],
    shaped: &[Shaped],
    ranges: &[Range<usize>],
    rows: &mut [Row],
    body: usize,
    leading: NonZeroU32,
) -> Vec<u8> {
    let mut below = 0;
    // Count the skips at each boundary. In amsart the short skips
    // have different natural lengths but the same stretch as a full
    // skip. A zero-length short skip and an omitted skip differ.
    let mut skips = vec![0; body];
    for i in 0..body {
        let p = &paragraphs[i];
        if !p.display_math {
            below = 0;
            continue;
        }
        // The abstract box uses the display skips and jot of \Small.
        let leading = if p.article_summary {
            p.line_pitch.unwrap_or(leading)
        } else {
            leading
        };
        let pitch = u64::from(leading.get());
        let medium = ams::medium_skip(pitch);
        let jot = (pitch + 2) / 4;
        let start = ranges[i].start;
        let after_display = i > 0 && paragraphs[i - 1].display_math;
        // A display in vertical mode follows an empty first line, even
        // when the preceding proof ended with a right-aligned QED.
        let starts_paragraph = (i > 0 && p.article_paragraph_start)
            || matches!(
                p.article_after,
                super::ArticleSkip::Theorem | super::ArticleSkip::Proof
            )
            || (i > 0
                && paragraphs[i - 1].keep_next
                && paragraphs[i - 1].article_skip == super::ArticleSkip::Section);
        let continued = after_display && p.article_skip == super::ArticleSkip::AlignmentRow;
        // TeX omits the display skip on the side occupied by a detached
        // number. That extra baseline stays inside the indivisible row.
        let offset = if p.tagged_equation() {
            shaped[i].tag_offset
        } else {
            0.
        };
        let extra = (offset.abs() * 1000.).round() as u32;
        if offset != 0. {
            let line = if offset < 0. { start } else { ranges[i].end };
            if let Some(r) = rows.get_mut(line) {
                r.pitch = NonZeroU32::new(r.pitch.unwrap_or(leading).get().saturating_add(extra));
            }
        }
        let short = !matches!(
            p.article_skip,
            super::ArticleSkip::Alignment | super::ArticleSkip::AlignmentRow
        ) && !p.composition.ams_first
            && !p.left_label
            && (i == 0
                || (!paragraphs[i - 1].keep_next || p.article_summary || starts_paragraph)
                    && rows[start - 1].table.is_none()
                    && (starts_paragraph
                        || after_display
                        || shaped[i - 1].edges[1] + 2. <= shaped[i].edges[0]));
        if continued {
            rows[start].before = jot;
        } else {
            let natural = below + if short || offset < 0. { 0 } else { medium };
            if starts_paragraph {
                // The previous display's below skip, or a heading or
                // statement skip, precedes the empty first line. Keep
                // it independent of the (possibly short) above skip.
                skips[i] = u8::from(offset >= 0.);
                if after_display && below != 0 {
                    rows[start].before += below;
                    skips[i] += 1;
                }
            } else if rows[start].before <= natural {
                rows[start].before = natural;
                skips[i] = u8::from(below != 0) + u8::from(offset >= 0.);
            }
        }
        // A multline is one tall object based on its last row. Set its
        // pitch from the first row. amsmath opens that row by jot too.
        if let Some((_, rise)) = p.multline.first()
            && let Some(size) = p.runs.first().and_then(|run| run.size)
        {
            let offset = (*rise as f32 * size).round() as u32;
            rows[start].pitch = NonZeroU32::new(leading.get().saturating_add(offset));
            rows[start].before += jot;
        }
        below = if offset > 0. {
            0
        } else if short {
            // Round the short skip from the original pitch, not from
            // an already rounded medium skip.
            (7 * pitch + 20) / 40
        } else {
            medium
        };
        if i + 1 < body
            && !paragraphs[i + 1].display_math
            && (!p.article_summary || paragraphs[i + 1].article_summary)
        {
            let after = &mut rows[ranges[i + 1].start];
            if below != 0 && after.before <= below {
                after.before = below;
                skips[i + 1] = 1;
            }
        }
    }
    skips
}

// A rule and \skip\footins belong to the first marked note of a
// column. Test the last mark's row to charge this only once, even
// when the page builder considers a different starting line.
pub(super) fn insertion(rows: &[Row], i: usize, last: &Row) -> u64 {
    let (at, skip) = last.note_rule;
    last.extra - prefix(rows, i) + if at as usize > i { u64::from(skip) } else { 0 }
}

pub(super) fn prefix(rows: &[Row], i: usize) -> u64 {
    if i == 0 { 0 } else { rows[i - 1].extra }
}

pub(super) fn chain(
    rows: &mut [Row],
    height: NonZeroU32,
    leading: NonZeroU32,
    gap: u32,
) -> Result<(), Error> {
    let mut previous: Option<&Row> = None;
    for row in rows.iter_mut() {
        if row.up.saturating_add(row.down) > u64::from(height.get()) {
            return Err(typeset::Error::NoPagination.into());
        }
        if let Some(prev) = previous {
            if let Some(cell) = row.table.as_ref() {
                if cell.continuation {
                    // The first cell carries the ascent and depth of the
                    // whole row. Position labels relative to its baseline.
                    row.baseline = prev.baseline;
                    previous = Some(row);
                    continue;
                }
                if !cell.first && cell.paths.is_none() {
                    row.baseline = prev
                        .baseline
                        .checked_add(prev.down)
                        .and_then(|v| v.checked_add(row.up))
                        .ok_or(Error::Overflow)?;
                    previous = Some(row);
                    continue;
                }
            }
            let boxes = prev.down + row.up;
            let step = if row.exact_gap {
                boxes
            } else {
                u64::from(row.pitch.unwrap_or(leading).get()).max(boxes + u64::from(gap))
            };
            row.baseline = prev
                .baseline
                .checked_add(step)
                .and_then(|v| v.checked_add(row.before))
                .ok_or(Error::Overflow)?;
        }
        previous = Some(row);
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn pages(
    rows: &mut [Row],
    lengths: &[NonZeroU32],
    height: NonZeroU32,
    leading: NonZeroU32,
    gap: u32,
    style: PageStyle,
) -> Result<pagination::Layout, Error> {
    with_starts(
        rows,
        lengths,
        Metrics {
            height,
            leading,
            gap,
        },
        style,
        &[],
        &[],
        &ams::Skips::default(),
        &[],
        BreakAlgorithm::Yumark,
        pagination::Fragments::Pairs,
    )
}

// A manual break is a boundary between two paragraphs. Retain one global
// prefix sum for footnotes and one set of row offsets for PDF destinations.
fn with_starts(
    rows: &mut [Row],
    lengths: &[NonZeroU32],
    metrics: Metrics,
    style: PageStyle,
    starts: &[usize],
    requests: &[(usize, u64)],
    glue: &ams::Skips,
    ps: &[Paragraph],
    algorithm: BreakAlgorithm,
    fragments: pagination::Fragments,
) -> Result<pagination::Layout, Error> {
    let Metrics {
        height,
        leading,
        gap,
    } = metrics;
    chain(rows, height, leading, gap)?;
    let mut total = 0u64;
    for row in rows.iter_mut() {
        total = total.checked_add(row.extra).ok_or(Error::Overflow)?;
        row.extra = total;
    }
    // The page-local search never drops a row when an attachment, a
    // keep group or a later locked boundary makes its choice impossible.
    // Retry the same unmodified list with the constrained suffix search.
    let tables = rows.iter().any(|r| r.table.is_some());
    if algorithm == BreakAlgorithm::Tex
        && let Some(layout) = tex::paginate(
            rows,
            ps,
            u64::from(height.get()),
            style,
            starts,
            requests,
            glue,
        )
    {
        return Ok(layout);
    }
    #[cfg(feature = "layout-trace")]
    if style == PageStyle::AmsArticle && super::layout_trace::enabled() {
        super::layout_trace::record(serde_json::json!({"kind":"page-search","method":"yumark"}));
    }
    // The suffix search expects one height for all candidates. Charge
    // each page the difference from the largest possible frame, so
    // the cost is still the square of its actual remaining space.
    let normal = u64::from(height.get());
    let height = glue.goals.maximum(height);
    let frame = u64::from(height.get());
    // Each page starts a fresh baseline chain. Subtraction cancels the
    // distance across the cut, including any clearance for tall boxes.
    let used = |i: usize, j: usize| {
        let a = &rows[i];
        let b = &rows[j - 1];
        if a.locked || (j < rows.len() && rows[j].locked) {
            return u64::MAX;
        }
        let next = starts.get(starts.partition_point(|&k| k <= i)).copied();
        if next.is_some_and(|k| k < j) {
            return u64::MAX;
        }
        let repeat = a
            .table
            .as_ref()
            .and_then(|cell| cell.repeat)
            .map_or(0, |h| h.height);
        let height_to = |b: &Row| {
            let depth = if glue.is_empty() {
                0
            } else {
                tex::allowed_depth(b, style, ps)
            };
            top_skip(a, style)
                + (b.baseline - a.baseline)
                + (b.down - depth)
                + insertion(rows, i, b)
                + repeat
        };
        let goal = glue.goals.sheet(normal, i, j).0;
        let used = height_to(b).saturating_add(frame - goal);
        // Only a reservation strictly inside this candidate can rule it
        // out. The requested block may always begin a fresh page. Honor a
        // conditional cut at the end like an explicit one in the cost model.
        let mut forced = next == Some(j);
        if !requests.is_empty() {
            let first = requests.partition_point(|&(at, _)| at <= i);
            for &(at, room) in &requests[first..] {
                if at > j {
                    break;
                }
                if height_to(&rows[at - 1]).saturating_add(room) > glue.goals.sheet(normal, i, at).0
                {
                    if at < j {
                        return u64::MAX;
                    }
                    forced = true;
                }
            }
        }
        // An AMS article ends with infinitely stretchable vertical space.
        // This absorbs the last page's slack only after the actual text
        // and its footnotes have been measured. Never hide an overflow.
        if !glue.is_empty() {
            glue.cost(
                i,
                j,
                used,
                u64::from(height.get()),
                forced || j == rows.len(),
            )
        } else if forced || style == PageStyle::AmsArticle && j == rows.len() {
            used.max(u64::from(height.get()))
        } else {
            used
        }
    };
    // The native search compares page count first and squared slack
    // second. A penalty of 100 costs one line's squared pitch. Offset
    // negative rewards equally on every page of a candidate layout.
    let min_penalty = rows
        .iter()
        .map(|r| r.page_penalty)
        .min()
        .unwrap_or(0)
        .min(0);
    let price = |j: usize| {
        let p = rows.get(j).map_or(0, |r| r.page_penalty);
        let weight = (i64::from(p) - i64::from(min_penalty)) as u128;
        (weight * u128::from(leading.get()).pow(2) / 100).min(u128::from(u64::MAX)) as u64
    };
    if tables {
        // Count a diagram or a table row only once. Otherwise an
        // arbitrarily wide row could exceed the page's line limit even
        // though its height fits. Preserve all prose widow/orphan rules.
        let mut boundaries = Vec::new();
        let mut groups = Vec::new();
        let mut previous = None;
        let mut first = 0;
        let mut limit = 1;
        for (at, row) in rows.iter().enumerate() {
            if row.table.as_ref().is_some_and(|c| c.continuation) {
                continue;
            }
            if previous != Some(row.paragraph) {
                groups.push(NonZeroU32::MIN);
            } else if let Some(n) = groups.last_mut() {
                *n = n.checked_add(1).ok_or(Error::Overflow)?;
            }
            previous = Some(row.paragraph);
            boundaries.push(at);
            while row.baseline - rows[boundaries[first]].baseline > u64::from(height.get()) {
                first += 1;
            }
            limit = limit.max(boundaries.len() - first);
        }
        boundaries.push(rows.len());
        let limit = u32::try_from(limit).map_err(|_| Error::Overflow)?;
        let mut layout = pagination::paginate_by(
            height,
            &groups,
            rows.len(),
            limit,
            fragments,
            |i, j| used(boundaries[i], boundaries[j]),
            |j| price(boundaries[j]),
        )
        .map_err(typeset::Error::Resource)?
        .ok_or(typeset::Error::NoPagination)?;
        let mut start = 0;
        for count in &mut layout.lines {
            let end = start + *count as usize;
            *count =
                u32::try_from(boundaries[end] - boundaries[start]).map_err(|_| Error::Overflow)?;
            start = end;
        }
        return Ok(layout);
    }
    let shortest = rows
        .iter()
        .filter_map(|row| row.pitch)
        .fold(leading, NonZeroU32::min);
    let max_rows = (height.get() / shortest).saturating_add(1);
    pagination::paginate_by(
        height,
        lengths,
        rows.len(),
        max_rows,
        fragments,
        used,
        price,
    )
    .map_err(typeset::Error::Resource)?
    .ok_or(typeset::Error::NoPagination.into())
}

#[cfg(test)]
mod tests {
    use super::super::tests::{n, row};
    use super::*;

    #[test]
    fn paragraph_and_word_penalties_add_at_the_same_cut() {
        let mut rows = vec![row(80, 20); 7];
        for (line, p) in rows.iter_mut().zip([0, 0, 1, 1, 1, 2, 3]) {
            line.paragraph = p;
        }
        rows[1].page_penalty = 9_700;
        rows[3].page_penalty = 9_849;
        paragraph_costs(&mut rows, |_| ParagraphPenalties::LATEX, |p| p == 2);
        // Two lines pay both costs plus the cost of a split word.
        assert_eq!(rows[1].page_penalty, 10_000);
        assert!(rows[1].locked);
        assert_eq!(rows[3].page_penalty, 9_999);
        assert!(!rows[3].locked);
        assert_eq!(rows[4].page_penalty, 50);
        assert_eq!(rows[5].page_penalty, 0);
        assert_eq!(rows[6].page_penalty, 0);
    }

    #[test]
    fn both_page_searches_can_release_a_single_widow_or_club_line() {
        for use_tex in [false, true] {
            for club in [false, true] {
                let ps: [Paragraph; 4] = std::array::from_fn(|_| Paragraph::default());
                let split = |costs| {
                    let mut rows = vec![row(80, 20); 6];
                    let ids = if club {
                        [0, 1, 2, 2, 2, 3]
                    } else {
                        [0, 1, 1, 1, 2, 3]
                    };
                    let lengths = if club {
                        [n(1), n(1), n(3), n(1)]
                    } else {
                        [n(1), n(3), n(1), n(1)]
                    };
                    for (line, id) in rows.iter_mut().zip(ids) {
                        line.paragraph = id;
                    }
                    paragraph_costs(&mut rows, |_| costs, |_| false);
                    with_starts(
                        &mut rows,
                        &lengths,
                        Metrics {
                            height: n(300),
                            leading: n(100),
                            gap: 0,
                        },
                        PageStyle::Standard,
                        &[],
                        &[],
                        &ams::Skips::default(),
                        &ps,
                        if use_tex {
                            BreakAlgorithm::Tex
                        } else {
                            BreakAlgorithm::Yumark
                        },
                        pagination::Fragments::Priced,
                    )
                    .unwrap()
                    .lines
                };
                let mut costs = ParagraphPenalties::PAIRS;
                assert_eq!(split(costs).len(), 3);
                if club {
                    costs.club = 150;
                } else {
                    costs.widow = 150;
                }
                assert_eq!(split(costs), [3, 3]);
            }
        }
    }
}
