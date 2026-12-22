//! The author supplies measured, indivisible boxes and legal cuts. Only the
//! layout pass knows the column width and the shaped number's advance.
use super::{Error, Object, Paragraph};
use std::cmp::Reverse;

/// Space before the next operator in thousandths of an em, dropped at a cut.
#[derive(Clone, Copy, PartialEq)]
pub enum MathBreak {
    Wide(u32),
    Relation(u32),
    Binary(u32),
}

impl MathBreak {
    pub(super) fn space(self) -> u32 {
        match self {
            Self::Wide(g) | Self::Relation(g) | Self::Binary(g) => g,
        }
    }
}

#[derive(Clone, PartialEq)]
pub(super) struct Equation {
    parts: Vec<(MathBreak, Object)>,
    gap: u32,
}

impl Paragraph {
    /// One numbered or unnumbered display. Each continuation begins with
    /// its operator. All continuations stay in the same column.
    pub fn breakable_display(
        whole: Object,
        first: Object,
        rest: Vec<(MathBreak, Object)>,
        gap: u32,
        size: Option<f32>,
    ) -> Result<Self, Error> {
        if first.width == 0 || rest.is_empty() || rest.iter().any(|(_, b)| b.width == 0) {
            return Err(Error::Geometry);
        }
        let width = rest.iter().try_fold(first.width, |w, (kind, b)| {
            w.checked_add(kind.space())?.checked_add(b.width)
        });
        if width != Some(whole.width) {
            return Err(Error::Geometry);
        }
        let mut p = Self::styled_display(whole, size);
        let mut parts = Vec::with_capacity(rest.len() + 1);
        parts.push((MathBreak::Relation(0), first));
        parts.extend(rest);
        p.equation = Some(Box::new(Equation { parts, gap }));
        Ok(p)
    }
}

pub(super) struct Wrapped {
    pub envelope: Object,
    pub rows: Vec<(Object, u32)>,
    pub offsets: Vec<Vec<(usize, u32)>>,
}

impl Equation {
    pub fn len(&self) -> usize {
        self.parts.len()
    }

    /// TeX can use the finite shrink of medmuskip before breaking an
    /// overwide slide formula. Only consume explicit binary-operator gaps.
    /// Keep the glyph boxes, relation spacing and number reserve intact.
    pub(super) fn fit_binary_glue(&self, room: u32, reserve: u64, em: f64) -> Option<Wrapped> {
        let available = u64::from(room).checked_sub(reserve)?;
        let target = (available as f64 * 1000. / em).floor() as u32;
        if (f64::from(target) * em / 1000.).ceil() as u64 > available {
            return None;
        }
        let mut row = self.parts.first()?.1;
        let mut width = 0u32;
        let mut capacity = 0u32;
        for &(cut, part) in &self.parts {
            width = width.checked_add(cut.space())?.checked_add(part.width)?;
            if let MathBreak::Binary(space) = cut {
                capacity += space;
            }
            row.up = row.up.max(part.up);
            row.down = row.down.max(part.down);
        }
        let excess = width.checked_sub(target)?;
        if excess == 0 || excess > capacity {
            return None;
        }
        let mut offsets = Vec::with_capacity(self.len());
        let mut x = 0;
        let mut glue = 0;
        for &(cut, part) in &self.parts {
            x += cut.space();
            if let MathBreak::Binary(space) = cut {
                glue += space;
            }
            // Round the cumulative adjustment so the last box ends
            // exactly at the target, even for many small gaps.
            let reduction = u64::from(glue) * u64::from(excess) / u64::from(capacity);
            offsets.push((part.id, x - reduction as u32));
            x += part.width;
        }
        row.width = target;
        Some(Wrapped {
            envelope: row,
            rows: vec![(row, 0)],
            offsets: vec![offsets],
        })
    }

    // Shrinking the whole formula before line breaking defeats its legal
    // cuts. Only apply the limit imposed by one indivisible part.
    pub(super) fn max_em(&self, room: f32, last: f32) -> f32 {
        self.parts
            .iter()
            .enumerate()
            .filter(|(_, (_, b))| b.width > 0)
            .map(|(i, (_, b))| {
                let available = if i + 1 == self.len() { last } else { room };
                (available - 0.02) * 1000. / b.width as f32
            })
            .fold(f32::INFINITY, f32::min)
    }

    // The final row alone shares its measure with the label. Fit in the
    // same units (and with the same rounding) as Shaped::append.
    pub fn layout(&self, room: u32, reserve: u64, em: f64, index: usize) -> Result<Wrapped, Error> {
        let end_room = u64::from(room).saturating_sub(reserve) as u32;
        let n = self.len();
        let mut starts = Vec::with_capacity(n);
        let mut ends = Vec::with_capacity(n);
        let mut end = 0u64;
        for &(kind, b) in &self.parts {
            let start = end
                .checked_add(u64::from(kind.space()))
                .ok_or(Error::Overflow)?;
            starts.push(start);
            end = start
                .checked_add(u64::from(b.width))
                .ok_or(Error::Overflow)?;
            ends.push(end);
        }
        let advance = |w: u64| (w as f64 * em / 1000.).ceil() as u64;
        let mut cuts = Vec::new();
        if advance(end) <= u64::from(end_room) {
            cuts.push(n);
        } else {
            // A legal cut precedes every piece except the first. A single
            // overwide piece therefore witnesses infeasibility.
            for (i, (_, b)) in self.parts.iter().enumerate() {
                let w = advance(u64::from(b.width));
                if w > u64::from(room) {
                    return Err(super::typeset::Error::TooWide {
                        paragraph: index,
                        source: 0..'\u{fffc}'.len_utf8(),
                        columns: w as usize,
                    }
                    .into());
                }
                if i + 1 == n && w > u64::from(end_room) {
                    return Err(Error::Furniture(format!(
                        "paragraph {}: no room for display label and one em gap",
                        index + 1
                    )));
                }
            }
            // One optimal suffix per cut. Removing a prefix cannot
            // increase the minimum line count. Stop as soon as a shorter
            // first row would require another line.
            let mut best = vec![(0usize, 0usize, 0usize, 0u128, Reverse(n)); n + 1];
            let mut right = n;
            for i in (0..n).rev() {
                let width = |j: usize| advance(ends[j - 1] - starts[i]);
                let available = |j: usize| u64::from(if j == n { end_room } else { room });
                while width(right) > available(right) {
                    right -= 1;
                }
                let score = |j: usize| {
                    let (rows, ordinary, binary, cost, _) = best[j];
                    let normal = j < n && !matches!(self.parts[j].0, MathBreak::Wide(_));
                    let bin = j < n && matches!(self.parts[j].0, MathBreak::Binary(_));
                    (
                        rows + 1,
                        ordinary + usize::from(normal),
                        binary + usize::from(bin),
                        cost + u128::from(available(j) - width(j)).pow(2),
                        Reverse(j),
                    )
                };
                let mut choice = score(right);
                for j in (i + 1..right).rev() {
                    if best[j].0 > best[right].0 {
                        break;
                    }
                    choice = choice.min(score(j));
                }
                best[i] = choice;
            }
            let mut i = 0;
            while i < n {
                i = best[i].4.0;
                cuts.push(i);
            }
        }
        let mut rows = Vec::with_capacity(cuts.len());
        let mut offsets = Vec::with_capacity(cuts.len());
        let mut i = 0;
        for j in cuts {
            let mut row = self.parts[i].1;
            let mut marks = Vec::with_capacity(j - i);
            for k in i..j {
                let b = self.parts[k].1;
                row.up = row.up.max(b.up);
                row.down = row.down.max(b.down);
                marks.push((
                    b.id,
                    u32::try_from(starts[k] - starts[i]).map_err(|_| Error::Overflow)?,
                ));
            }
            row.width = u32::try_from(ends[j - 1] - starts[i]).map_err(|_| Error::Overflow)?;
            rows.push(row);
            offsets.push(marks);
            i = j;
        }
        let (envelope, rows) = stack(rows, self.gap)?;
        Ok(Wrapped {
            envelope,
            rows,
            offsets,
        })
    }
}

// Both authored and automatic breaks use the last baseline for the number.
pub(super) fn stack(rows: Vec<Object>, gap: u32) -> Result<(Object, Vec<(Object, u32)>), Error> {
    let mut envelope = *rows.last().ok_or(Error::Geometry)?;
    let mut offset = 0u32;
    let mut parts = Vec::with_capacity(rows.len());
    for row in rows.into_iter().rev() {
        if !parts.is_empty() {
            offset = envelope
                .up
                .checked_add(gap)
                .and_then(|h| h.checked_add(row.down))
                .ok_or(Error::Overflow)?;
            envelope.up = offset.checked_add(row.up).ok_or(Error::Overflow)?;
            envelope.width = envelope.width.max(row.width);
        }
        parts.push((row, offset));
    }
    parts.reverse();
    Ok((envelope, parts))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn example(mask: usize) -> Equation {
        let parts = [2, 3, 1, 2, 1, 2]
            .into_iter()
            .enumerate()
            .map(|(id, width)| {
                let cut = if mask & (1 << id) == 0 {
                    MathBreak::Relation(1)
                } else {
                    MathBreak::Binary(2)
                };
                (
                    if id == 0 { MathBreak::Relation(0) } else { cut },
                    Object {
                        id,
                        width,
                        up: 3,
                        down: 1,
                    },
                )
            })
            .collect();
        Equation { parts, gap: 2 }
    }

    #[test]
    fn a_tight_slide_can_use_binary_spacing_without_losing_the_number() {
        let mut eq = example(0);
        eq.parts.truncate(4);
        eq.parts[1].0 = MathBreak::Binary(2);
        eq.parts[3].0 = MathBreak::Binary(2);
        // Width 13 at full spacing. Keep the relation gap and reserve
        // two units for the number. The binary gaps can give up four.
        let fit = eq.fit_binary_glue(12, 2, 1000.).unwrap();
        assert_eq!(fit.envelope.width, 10);
        assert_eq!(fit.offsets, [vec![(0, 0), (1, 3), (2, 7), (3, 8)]]);
        assert!(eq.fit_binary_glue(11, 2, 1000.).is_some());
        assert!(eq.fit_binary_glue(10, 2, 1000.).is_none());
        assert!(eq.fit_binary_glue(8, 9, 1000.).is_none());
        assert!(example(0).fit_binary_glue(15, 0, 1000.).is_none());
    }

    #[test]
    fn prefer_a_wide_gap_over_a_better_balanced_operator_break() {
        let mut eq = example(0);
        eq.parts.truncate(3);
        eq.parts[1].0 = MathBreak::Wide(2);
        eq.parts[2].1.width = 4;
        // 2, 3, 4 with spaces 2 and 1. At width 8 either cut is possible.
        let result = eq.layout(8, 0, 1000., 0).unwrap();
        assert_eq!(result.offsets, [vec![(0, 0)], vec![(1, 0), (2, 4)]]);
        assert_eq!(
            eq.layout(12, 0, 1000., 0).unwrap().offsets,
            [vec![(0, 0), (1, 4), (2, 8)]]
        );
    }

    #[test]
    fn compare_all_partitions_including_number_clearance() {
        for mask in (0..64).step_by(2) {
            let eq = example(mask);
            for width in 2u32..=24 {
                for reserve in 0..=3 {
                    let expected = (0..32)
                        .filter_map(|bits| {
                            let mut lengths = Vec::new();
                            let mut cost = 0;
                            let mut binaries = 0;
                            let mut used = 0;
                            for (i, &(kind, b)) in eq.parts.iter().enumerate() {
                                if used > 0 {
                                    used += kind.space();
                                }
                                used += b.width;
                                if i == 5 || bits & (1 << i) != 0 {
                                    let slack = width
                                        .checked_sub(used + if i == 5 { reserve } else { 0 })?;
                                    cost += slack * slack;
                                    lengths.push(Reverse(i + 1));
                                    if i < 5 && matches!(eq.parts[i + 1].0, MathBreak::Binary(_)) {
                                        binaries += 1;
                                    }
                                    used = 0;
                                }
                            }
                            Some((lengths.len(), binaries, cost, lengths))
                        })
                        .min()
                        .map(|(_, _, _, cuts)| cuts);
                    let actual = eq
                        .layout(width, u64::from(reserve), 1000., 0)
                        .ok()
                        .map(|w| {
                            let mut n = 0;
                            assert_eq!(w.rows.last().unwrap().1, 0);
                            assert_eq!(w.envelope.up, 3 + 6 * (w.rows.len() as u32 - 1));
                            w.offsets
                                .iter()
                                .map(|row| {
                                    assert_eq!(row[0], (n, 0));
                                    n += row.len();
                                    Reverse(n)
                                })
                                .collect::<Vec<_>>()
                        });
                    assert_eq!(actual, expected, "{mask} {width} {reserve}");
                }
            }
        }
    }
}
