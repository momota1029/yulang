//! The author supplies measured, indivisible boxes and legal cuts. Only the
//! layout pass knows the column width and the shaped number's advance.
use super::{Error, Object, Paragraph};
use std::cmp::Reverse;

mod expansion;
pub(super) use expansion::InlineInk;
pub use expansion::MathFragment;

/// Space before the next operator in thousandths of an em, dropped at a cut.
#[derive(Clone, Copy, PartialEq)]
pub enum MathBreak {
    Wide(u32),
    Relation(u32),
    Binary(u32),
    /// AMS \bmod has rigid kerns and its own inline penalty.
    Modulo(u32),
    /// The nonbreaking elastic skip after an AMS mapping colon.
    Mapping(u32),
    /// Inline text-font control space, including any adjacent math skip.
    Word {
        space: u32,
        italic: bool,
    },
}

impl MathBreak {
    fn shrink(self) -> u32 {
        if let Self::Binary(space) = self {
            space
        } else {
            0
        }
    }

    pub(super) fn space(self) -> u32 {
        match self {
            Self::Wide(g)
            | Self::Relation(g)
            | Self::Binary(g)
            | Self::Modulo(g)
            | Self::Mapping(g) => g,
            Self::Word { space, .. } => space,
        }
    }
}

#[derive(Clone, PartialEq)]
pub(super) struct Equation {
    parts: Vec<(MathBreak, Object)>,
    // Positions in parts with elastic spacing but no legal line break.
    joined: Vec<usize>,
    gap: u32,
}

impl Paragraph {
    // Unlike a row with legal math breaks, an indivisible inference
    // arrives without an Equation. Both sizing and placement must
    // agree about the spare paper margin before either scales it.
    pub(super) fn unbreakable_alignment(&self) -> bool {
        self.display_math
            && self.composition.ams_first
            && self.composition.full_display()
            && self.equation.is_none()
            && self.end_label.is_none()
            && self.multline.is_empty()
            && self.slide.is_none()
            && self.callouts.is_empty()
            && self.runs.len() == 1
    }

    pub(super) fn elastic_display(&self, margin: u32) -> bool {
        margin > 0 && self.slide.is_none()
            || self.slide_format.is_some_and(|s| s.themed())
            || self.slide_format.is_none() && self.composition.enabled && !self.composition.xe
            || self.article_ink
    }

    /// One numbered or unnumbered display. Each continuation begins with
    /// its operator. All continuations stay in the same column.
    pub fn breakable_display(
        whole: Object,
        first: Object,
        rest: Vec<(MathBreak, Object)>,
        gap: u32,
        size: Option<f32>,
    ) -> Result<Self, Error> {
        Self::spaced_display(whole, first, rest, gap, size, &[])
    }

    /// A breakable display with unbreakable spaces, as in spaced_inline.
    /// For example, both gaps in a + b can shrink, but only the gap
    /// before the plus permits a new row. Indices refer to rest.
    pub fn spaced_display(
        whole: Object,
        first: Object,
        rest: Vec<(MathBreak, Object)>,
        gap: u32,
        size: Option<f32>,
        joined: &[usize],
    ) -> Result<Self, Error> {
        if joined.windows(2).any(|w| w[0] >= w[1])
            || joined.last().is_some_and(|&i| i >= rest.len())
        {
            return Err(Error::Geometry);
        }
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
        let joined = joined.iter().map(|&i| i + 1).collect();
        p.equation = Some(Box::new(Equation { parts, joined, gap }));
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

    fn minimum(&self) -> u64 {
        self.parts.iter().fold(0u64, |w, (gap, b)| {
            let fixed = gap.space() - gap.shrink();
            w + u64::from(fixed) + u64::from(b.width)
        })
    }

    // TeX leaves an unusually wide display at the left
    // margin, after using all the available medium-space shrink. Only
    // preserve that single row if the entire ink fits on the sheet.
    pub(super) fn display_measure(&self, room: u32, margin: u32, em: f64) -> u32 {
        Self::with_margin(self.minimum(), room, margin, em)
    }

    pub(super) fn with_margin(width: u64, room: u32, margin: u32, em: f64) -> u32 {
        let needed = (width as f64 * em / 1000.).ceil() as u32;
        if needed > room && needed - room <= margin {
            needed
        } else {
            room
        }
    }

    /// TeX can use the finite shrink of medmuskip before breaking an
    /// overwide formula. Only consume explicit binary-operator gaps.
    /// Keep the glyph boxes, relation spacing and number reserve intact.
    pub(super) fn fit_binary_glue(&self, room: u32, reserve: u64, em: f64) -> Option<Wrapped> {
        let available = u64::from(room).checked_sub(reserve)?;
        let target = Self::limit(available, em);
        let (row, offsets) = Self::compact_row(&self.parts, target)?;
        Some(Wrapped {
            envelope: row,
            rows: vec![(row, 0)],
            offsets: vec![offsets],
        })
    }

    // Largest width whose rounded advance fits. Multiplying back
    // guards against division just below or above an integer.
    fn limit(room: u64, em: f64) -> u32 {
        let w = (room as f64 * 1000. / em).floor() as u32;
        let fits = |x| (f64::from(x) * em / 1000.).ceil() as u64 <= room;
        if !fits(w) {
            w.saturating_sub(1)
        } else if fits(w.saturating_add(1)) {
            w.saturating_add(1)
        } else {
            w
        }
    }

    // A cut removes the first gap, including its shrink. All other
    // gaps follow the same rules as a single unbroken display.
    fn compact_row(
        parts: &[(MathBreak, Object)],
        target: u32,
    ) -> Option<(Object, Vec<(usize, u32)>)> {
        let mut row = parts.first()?.1;
        let gaps = || {
            parts
                .iter()
                .enumerate()
                .map(|(i, &(cut, b))| (if i == 0 { MathBreak::Relation(0) } else { cut }, b))
        };
        let mut width = 0u32;
        let mut capacity = 0u32;
        for (cut, part) in gaps() {
            width = width.checked_add(cut.space())?.checked_add(part.width)?;
            capacity += cut.shrink();
            row.up = row.up.max(part.up);
            row.down = row.down.max(part.down);
        }
        let excess = width.checked_sub(target)?;
        if excess == 0 || excess > capacity {
            return None;
        }
        let mut offsets = Vec::with_capacity(parts.len());
        let mut x = 0;
        let mut glue = 0;
        for (cut, part) in gaps() {
            x += cut.space();
            glue += cut.shrink();
            // Round the cumulative adjustment so the last box ends
            // exactly at the target, even for many small gaps.
            let reduction = u64::from(glue) * u64::from(excess) / u64::from(capacity);
            offsets.push((part.id, x - reduction as u32));
            x += part.width;
        }
        row.width = target;
        Some((row, offsets))
    }

    // Each range is indivisible, even if some of its gaps can shrink.
    fn groups(&self) -> impl Iterator<Item = std::ops::Range<usize>> + '_ {
        let mut start = 0;
        let mut joined = self.joined.iter().copied().peekable();
        std::iter::from_fn(move || {
            if start == self.len() {
                return None;
            }
            let mut end = start + 1;
            while joined.next_if_eq(&end).is_some() {
                end += 1;
            }
            let group = start..end;
            start = end;
            Some(group)
        })
    }

    // Use the same minimum for sizing and wrapping. A joined operator
    // and operand can lose their internal gap without a cut.
    pub(super) fn max_em(&self, room: f32, last: f32, elastic: bool) -> f32 {
        self.groups()
            .map(|g| {
                let available = if g.end == self.len() { last } else { room };
                let width = self.parts[g]
                    .iter()
                    .enumerate()
                    .fold(0u64, |w, (i, &(gap, b))| {
                        let space = if i == 0 {
                            0
                        } else if elastic {
                            gap.space() - gap.shrink()
                        } else {
                            gap.space()
                        };
                        w + u64::from(space) + u64::from(b.width)
                    });
                (available - 0.02) * 1000. / width as f32
            })
            .fold(f32::INFINITY, f32::min)
    }

    // The final row alone shares its measure with the label. Fit in the
    // same units (and with the same rounding) as Shaped::append.
    pub fn layout(
        &self,
        room: u32,
        reserve: u64,
        em: f64,
        index: usize,
        elastic: bool,
    ) -> Result<Wrapped, Error> {
        let end_room = u64::from(room).saturating_sub(reserve) as u32;
        let n = self.len();
        let mut starts = Vec::with_capacity(n);
        let mut ends = Vec::with_capacity(n);
        let mut shrink = Vec::with_capacity(n);
        let mut capacity = 0u64;
        let mut end = 0u64;
        for &(kind, b) in &self.parts {
            let start = end
                .checked_add(u64::from(kind.space()))
                .ok_or(Error::Overflow)?;
            starts.push(start);
            if elastic {
                capacity += u64::from(kind.shrink());
            }
            shrink.push(capacity);
            end = start
                .checked_add(u64::from(b.width))
                .ok_or(Error::Overflow)?;
            ends.push(end);
        }
        let advance = |w: u64| (w as f64 * em / 1000.).ceil() as u64;
        let limit = Self::limit(u64::from(room), em);
        let last = Self::limit(u64::from(end_room), em);
        let mut cuts = Vec::new();
        if advance(end) <= u64::from(end_room) {
            cuts.push(n);
        } else {
            // Prefix sums exclude the leading gap of each candidate.
            // A joined gap contributes shrink but never creates a cut.
            let groups = self.groups().collect::<Vec<_>>();
            let n = groups.len();
            let span = |i: usize, j: usize| {
                let a = groups[i].start;
                let b = groups[j - 1].end - 1;
                let width = ends[b] - starts[a];
                (width, width - (shrink[b] - shrink[a]))
            };
            let allowed = |j: usize| u64::from(if j == n { last } else { limit });
            for i in 0..n {
                let min_width = span(i, i + 1).1;
                if min_width > u64::from(limit) {
                    let w = advance(min_width);
                    return Err(super::typeset::Error::TooWide {
                        paragraph: index,
                        source: 0..'\u{fffc}'.len_utf8(),
                        columns: w as usize,
                    }
                    .into());
                }
                if i + 1 == n && min_width > u64::from(last) {
                    return Err(Error::Furniture(format!(
                        "paragraph {}: no room for display label and one em gap",
                        index + 1
                    )));
                }
            }
            // One optimal suffix per cut. Removing a prefix cannot
            // increase the minimum line count. Stop as soon as a shorter
            // first row would require another line.
            // Prefer natural gaps whenever they can achieve the same
            // row count. Only then rank the break type and balance.
            let mut best = vec![(0usize, 0u64, 0usize, 0usize, 0u128, Reverse(n)); n + 1];
            let mut right = n;
            for i in (0..n).rev() {
                while span(i, right).1 > allowed(right) {
                    right -= 1;
                }
                let score = |j: usize| {
                    let (rows, compression, ordinary, binary, cost, _) = best[j];
                    let width = span(i, j).0;
                    let available = u64::from(if j == n { end_room } else { room });
                    let normal =
                        j < n && !matches!(self.parts[groups[j].start].0, MathBreak::Wide(_));
                    let bin = j < n
                        && matches!(
                            self.parts[groups[j].start].0,
                            MathBreak::Binary(_) | MathBreak::Modulo(_)
                        );
                    (
                        rows + 1,
                        compression + width.saturating_sub(allowed(j)),
                        ordinary + usize::from(normal),
                        binary + usize::from(bin),
                        cost + u128::from(available.abs_diff(advance(width))).pow(2),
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
                i = best[i].5.0;
                cuts.push(groups[i - 1].end);
            }
        }
        let mut rows = Vec::with_capacity(cuts.len());
        let mut offsets = Vec::with_capacity(cuts.len());
        let mut i = 0;
        for j in cuts {
            let target = if j == n { last } else { limit };
            if elastic && ends[j - 1] - starts[i] > u64::from(target) {
                let (row, marks) =
                    Self::compact_row(&self.parts[i..j], target).ok_or(Error::Geometry)?;
                rows.push(row);
                offsets.push(marks);
                i = j;
                continue;
            }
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
        Equation {
            parts,
            joined: vec![],
            gap: 2,
        }
    }

    #[test]
    fn a_wide_display_can_use_only_the_available_outer_margin() {
        let eq = example(0);
        // Eleven units of ink and five relation spaces. The display
        // cannot borrow a single extra unit beyond the allowed margin.
        assert_eq!(eq.display_measure(12, 4, 1000.), 16);
        assert_eq!(eq.display_measure(12, 3, 1000.), 12);
        assert_eq!(eq.display_measure(16, 5, 1000.), 16);
        assert_eq!(eq.display_measure(16, 1, 1000.01), 17);
        assert_eq!(eq.display_measure(16, 0, 1000.01), 16);
        assert_eq!(Equation::with_margin(17, 16, 1, 1000.), 17);
        assert_eq!(Equation::with_margin(18, 16, 1, 1000.), 16);
        // Prefer all finite shrink before using any extra margin.
        let elastic = example(usize::MAX);
        assert_eq!(elastic.display_measure(9, 5, 1000.), 11);
        let row = elastic.fit_binary_glue(11, 0, 1000.).unwrap();
        assert_eq!(row.envelope.width, 11);
        assert_eq!(row.offsets[0].last(), Some(&(5, 9)));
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
    fn both_sides_of_an_operator_can_shrink_but_only_one_can_break() {
        let mut eq = example(0);
        eq.parts.truncate(3);
        eq.parts[0].1.width = 5;
        eq.parts[1].1.width = 2;
        eq.parts[2].1.width = 5;
        eq.parts[1].0 = MathBreak::Binary(2);
        eq.parts[2].0 = MathBreak::Binary(2);
        eq.joined = vec![2];
        let fit = eq.fit_binary_glue(16, 2, 1000.).unwrap();
        assert_eq!(fit.offsets, [vec![(0, 0), (1, 6), (2, 9)]]);
        assert_eq!(fit.envelope.width, 14);
        assert!(eq.fit_binary_glue(12, 0, 1000.).is_some());
        assert!(eq.fit_binary_glue(11, 0, 1000.).is_none());
        assert_eq!(
            eq.layout(10, 0, 1000., 0, false).unwrap().offsets,
            [vec![(0, 0)], vec![(1, 0), (2, 4)]]
        );
        assert!(eq.layout(8, 0, 1000., 0, false).is_err());
        assert!(eq.layout(12, 4, 1000., 0, false).is_err());
        assert!((eq.max_em(10.02, 9.02, false) - 1000.).abs() < 0.01);
        assert!((eq.max_em(10.02, 7.02, true) - 1000.).abs() < 0.01);
        let wrapped = eq.layout(12, 4, 1000., 0, true).unwrap();
        assert_eq!(wrapped.offsets, [vec![(0, 0)], vec![(1, 0), (2, 3)]]);
        assert_eq!(wrapped.rows[1].0.width, 8);
        assert!(eq.layout(11, 5, 1000., 0, true).is_err());
        let mut unbreakable = eq.clone();
        unbreakable.joined = vec![1, 2];
        assert!((unbreakable.max_em(12.02, 12.02, true) - 1000.).abs() < 0.01);
        assert!((unbreakable.max_em(12.02, 12.02, false) - 750.).abs() < 0.01);

        let whole = Object {
            width: 16,
            ..eq.parts[0].1
        };
        let make = |joins: &[usize]| {
            Paragraph::spaced_display(whole, eq.parts[0].1, eq.parts[1..].to_vec(), 2, None, joins)
        };
        assert!(make(&[1]).is_ok());
        for invalid in [&[2][..], &[1, 0], &[0, 0]] {
            assert!(make(invalid).is_err());
        }
    }

    #[test]
    fn prefer_a_wide_gap_over_a_better_balanced_operator_break() {
        let mut eq = example(0);
        eq.parts.truncate(3);
        eq.parts[1].0 = MathBreak::Wide(2);
        eq.parts[2].1.width = 4;
        // 2, 3, 4 with spaces 2 and 1. At width 8 either cut is possible.
        let result = eq.layout(8, 0, 1000., 0, false).unwrap();
        assert_eq!(result.offsets, [vec![(0, 0)], vec![(1, 0), (2, 4)]]);
        assert_eq!(
            eq.layout(12, 0, 1000., 0, false).unwrap().offsets,
            [vec![(0, 0), (1, 4), (2, 8)]]
        );
    }

    #[test]
    fn compare_all_partitions_including_number_clearance() {
        for elastic in [false, true] {
            for mask in (0..64).step_by(2) {
                let mut eq = example(mask);
                // Exhaustive partition oracle for both ordinary and joined cuts.
                for joined in [vec![], vec![1, 3, 4], vec![2, 5], vec![1, 2, 3, 4, 5]] {
                    eq.joined = joined;
                    for width in 2u32..=24 {
                        for reserve in 0..=3 {
                            let expected = (0..32)
                                .filter_map(|bits| {
                                    let mut lengths = Vec::new();
                                    let mut cost = 0;
                                    let mut binaries = 0;
                                    let mut used = 0;
                                    let mut shrink = 0;
                                    let mut compression = 0;
                                    for (i, &(kind, b)) in eq.parts.iter().enumerate() {
                                        if used > 0 {
                                            used += kind.space();
                                            if elastic {
                                                shrink += kind.shrink();
                                            }
                                        }
                                        used += b.width;
                                        if i == 5 || bits & (1 << i) != 0 {
                                            if eq.joined.contains(&(i + 1)) {
                                                return None;
                                            }
                                            let limit = width.checked_sub(if i == 5 {
                                                reserve
                                            } else {
                                                0
                                            })?;
                                            let excess = used.saturating_sub(limit);
                                            if excess > shrink {
                                                return None;
                                            }
                                            compression += excess;
                                            shrink = 0;
                                            let adjustment = limit.abs_diff(used);
                                            cost += adjustment * adjustment;
                                            lengths.push(Reverse(i + 1));
                                            if i < 5
                                                && matches!(eq.parts[i + 1].0, MathBreak::Binary(_))
                                            {
                                                binaries += 1;
                                            }
                                            used = 0;
                                        }
                                    }
                                    Some((lengths.len(), compression, binaries, cost, lengths))
                                })
                                .min()
                                .map(|(_, _, _, _, cuts)| cuts);
                            let actual = eq
                                .layout(width, u64::from(reserve), 1000., 0, elastic)
                                .ok()
                                .map(|w| {
                                    let mut n = 0;
                                    for (line, ((row, _), marks)) in
                                        w.rows.iter().zip(&w.offsets).enumerate()
                                    {
                                        let label =
                                            if line + 1 == w.rows.len() { reserve } else { 0 };
                                        assert!(row.width + label <= width);
                                        let mut right = 0;
                                        for &(id, x) in marks {
                                            assert!(x >= right);
                                            right = x + eq.parts[id].1.width;
                                        }
                                        assert_eq!(right, row.width);
                                    }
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
                            assert_eq!(
                                actual, expected,
                                "{mask} {width} {reserve} {elastic} {:?}",
                                eq.joined
                            );
                        }
                    }
                }
            }
        }
    }
}
