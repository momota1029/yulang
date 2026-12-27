//! Beamer unboxes a single vertical list with \vsplit. Keep the distances
//! measured before the split, dropping interline glue at a new page.
use super::{Paragraph, Row, layers, setting};

fn together(a: &Row, b: &Row, ps: &[Paragraph]) -> bool {
    let (p, q) = (&ps[a.paragraph], &ps[b.paragraph]);
    let (left, right) = (setting(p), setting(q));
    if let Some(c) = left.column
        && right.column.is_some_and(|d| d.group == c.group)
    {
        return true;
    }
    if let Some(c) = &p.slide_cell
        && q.slide_cell.as_ref().is_some_and(|d| d.id == c.id)
    {
        return true;
    }
    if a.paragraph == b.paragraph {
        return p.display_math
            || p.keep_whole
            || !p.callouts.is_empty()
            || left.color_box.is_some();
    }
    p.keep_next
        || left.side == 'h' && right.side == 'p'
        || left.side == 'p'
            && right.side == 'p'
            && left.color_box.is_some()
            && left.color_box == right.color_box
        || p.callouts.iter().any(|c| c.balanced() && !c.balanced_end)
}

struct Unit {
    start: usize,
    top: u64,
    bottom: u64,
    depth: u64,
    shrink: u64,
    forced: bool,
    penalty: u32,
}

fn units(ps: &[Paragraph], rows: &[Row], shrink: &[u64], bases: &[u64]) -> Vec<Unit> {
    let mut units = vec![];
    let mut i = 0;
    while i < rows.len() {
        let start = i;
        let p = &ps[rows[start].paragraph];
        let mut top = u64::MAX;
        let mut bottom = 0;
        loop {
            let ascent = if setting(p).side == 'w' && i == start {
                rows[i].up.max(super::em(1.5 * p.composition.quad))
            } else {
                rows[i].up
            };
            top = top.min(bases[i].saturating_sub(ascent));
            bottom = bottom.max(bases[i] + rows[i].down);
            i += 1;
            if i == rows.len() || !together(&rows[i - 1], &rows[i], ps) {
                break;
            }
        }
        let first = start == 0 || rows[start - 1].paragraph != rows[start].paragraph;
        let forced = first && p.slide_breaks.as_ref().is_some_and(|b| b.forced);
        // Avoid orphan lines and a break immediately before an equation.
        // Prefer these boundaries over losing text from an oversized unit.
        let penalty = if p.display_math
            && !setting(p).new_paragraph
            && start > 0
            && !ps[rows[start - 1].paragraph].display_math
        {
            10000
        } else if !first
            && (start == 1
                || rows[start - 2].paragraph != rows[start].paragraph
                || i == rows.len()
                || rows[i].paragraph != rows[start].paragraph)
        {
            150
        } else {
            0
        };
        let depth = if bottom == bases[i - 1] + rows[i - 1].down {
            rows[i - 1].down
        } else {
            0
        };
        units.push(Unit {
            start,
            top,
            bottom,
            depth,
            shrink: shrink[rows[i - 1].paragraph],
            forced,
            penalty,
        });
    }
    units
}

fn badness(distance: u64, available: u64) -> u32 {
    if distance == 0 {
        return 0;
    }
    if available == 0 {
        return 10000;
    }
    ((100. * (distance as f64 / available as f64).powi(3)).round() as u32).min(10000)
}

pub(super) fn split(
    ps: &mut [Paragraph],
    rows: &[Row],
    shrink: &[u64],
    start: u64,
    bottom: u64,
    [width, height]: [f32; 2],
    extra: [u64; 2],
) -> bool {
    if rows.is_empty() || ps.iter().any(|p| p.slide_breaks.is_none()) {
        return false;
    }
    let first = setting(&ps[0]);
    let fraction = ps[0].slide_breaks.as_ref().unwrap().fraction;
    let goal = (bottom as f64 * f64::from(fraction)).round() as u64;
    let normal = (f64::from(first.font(first.class as i32).1) * super::PT).round() as u64;
    let mut bases = Vec::with_capacity(rows.len());
    for group in rows.chunk_by(|a, b| a.paragraph == b.paragraph) {
        let base = u64::from(ps[group[0].paragraph].slide_format.unwrap().baseline);
        bases.extend(
            group
                .iter()
                .map(|r| base + r.baseline.saturating_sub(group[0].baseline)),
        );
    }
    let units = units(ps, rows, shrink, &bases);
    let mut from = 0;
    let mut page = 0;
    while from < units.len() {
        let unit = &units[from];
        let offset = if from == 0 {
            extra[0] as i64
        } else {
            // \splittopskip is the normal class baseline, not the font
            // selected part way through the proof.
            let ascent = bases[unit.start].saturating_sub(unit.top);
            (start + extra[1] + normal.saturating_sub(ascent)) as i64 - unit.top as i64
        };
        let initial = if from == 0 { 0 } else { unit.shrink };
        let mut best = None;
        let mut used = 0;
        for (i, u) in units.iter().enumerate().skip(from) {
            used = used.max(u.bottom.saturating_add_signed(offset));
            let capacity = u.shrink.saturating_sub(initial);
            if used > bottom + capacity {
                break;
            }
            // TeX's vert_break compares box height against the split
            // target. The trailing depth participates only when we pack
            // the physical frame (or append another box).
            let height = used.saturating_sub(u.depth);
            if height > goal + capacity && i > from {
                break;
            }
            let next = units.get(i + 1);
            let must = next.is_none_or(|n| n.forced);
            let cost = if must {
                0
            } else {
                let score = if height > goal {
                    badness(height - goal, capacity)
                } else {
                    badness(goal - height, bottom / 2)
                };
                score + next.unwrap().penalty
            };
            if best.is_none_or(|(_, prev, _, _)| cost <= prev) {
                best = Some((i + 1, cost, used, capacity));
            }
            if must {
                break;
            }
        }
        let Some((end, _, used, capacity)) = best else {
            return false;
        };
        let stop = units.get(end).map_or(rows.len(), |u| u.start);
        let range = unit.start..stop;
        let first_fill = if page == 0 {
            0
        } else {
            setting(&ps[rows[range.start].paragraph]).fill
        };
        let last_fill = if stop == rows.len() {
            first.total
        } else {
            setting(&ps[rows[stop - 1].paragraph]).fill
        };
        let stretch = u64::from(last_fill.saturating_sub(first_fill));
        let free = bottom.saturating_sub(used);
        let excess = used.saturating_sub(bottom);
        // The centered autobreak skips are finite (.4 and .6 paperheight).
        // natbib's topsep and normal bibsep contribute 2pt of stretch
        // each. An explicit \vfill takes precedence over all three.
        let paper = (height * 1000.).round() as u64;
        let bib_flex = |j: usize, p: &Paragraph| {
            let s = setting(p);
            if s.side == 'y'
                && s.column.is_none()
                && ((j == 0 && page == 0)
                    || (j > unit.start
                        && rows[j - 1].paragraph != rows[j].paragraph
                        && s.bibliography == Some(0)))
            {
                1993
            } else {
                0u64
            }
        };
        let total_flex = range
            .clone()
            .map(|j| bib_flex(j, &ps[rows[j].paragraph]))
            .sum::<u64>();
        let mut prior_flex = 0;
        for j in range {
            let i = rows[j].paragraph;
            let p = &mut ps[i];
            prior_flex += bib_flex(j, p);
            let fill = u64::from(setting(p).fill.saturating_sub(first_fill)).min(stretch);
            let shift = match first.align {
                't' => free * fill / (1 + stretch),
                'b' => free * (1 + fill) / (1 + stretch),
                's' => free * fill / stretch.max(1),
                _ if stretch > 0 => free * fill / stretch,
                _ if total_flex > 0 => free * (paper * 2 / 5 + prior_flex) / (paper + total_flex),
                _ => free * 2 / 5,
            };
            let reduce = if excess == 0 {
                0
            } else {
                let amount = shrink[i].saturating_sub(initial);
                (amount * excess + capacity / 2) / capacity
            };
            let base = (bases[j].saturating_add_signed(offset) + shift).saturating_sub(reduce);
            let b = p.slide_breaks.as_mut().unwrap();
            if b.lines.is_empty() {
                p.slide_format.as_mut().unwrap().baseline = base as u32;
                if let Some(cell) = p.slide_cell.as_mut() {
                    for rule in &mut cell.rules {
                        rule.y += base as f32 * 0.001;
                    }
                }
            }
            b.lines.push((page, base));
        }
        layers(ps, &rows[unit.start..stop], width);
        page += 1;
        from = end;
    }
    true
}
