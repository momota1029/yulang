//! Vertical dimensions of a tabular in a Beamer paragraph. Rule weights
//! are fixed when booktabs is loaded, while the strut follows the local
//! font. A wrapped cell contributes the depth of all its continuation lines.
use super::super::super::super::SlideLayer;
use super::{Cursor, PT, Paragraph, Row, em, setting};

impl Cursor {
    pub(super) fn tabular(&mut self, ps: &mut [Paragraph], rows: &[Row], shrink: &mut [u64]) {
        let first = rows[0].paragraph;
        let last = rows.last().unwrap().paragraph;
        let flow = setting(&ps[first]);
        let quad = flow.quad() * PT as f32;
        let ex = quad * 4. / 9.;
        // The table's surrounding size sets the row strut and math axis.
        // A smaller label or a drawing with its own unit in the first cell
        // must not change the pitch of every row.
        let size = ps[first].slide_cell.as_ref().unwrap().spec.size;
        let (em_pt, lead) = flow.font(i32::from(size) * 1000);
        let local = flow.sizes(&ps[first]).0;
        let scale = ps[first].composition.quad / local as f32;
        let pitch = em(lead as f32 * scale);
        let axis = em(em_pt as f32 * scale * 0.25);
        let mut height = 0;
        let mut i = 0;
        while i < rows.len() {
            let start = rows[i].paragraph;
            let head = ps[start].slide_cell.as_ref().unwrap();
            let spec = head.spec;
            let extra = head.gap;
            let space_after = head.space_after;
            let number = head.row;
            let (a, above, b) = head.before.with_ex(quad, ex, spec.stroke);
            let (c, below, d) = head.after.with_ex(quad, ex, spec.stroke);
            let strut = (pitch as f32 * spec.stretch).round() as u64;
            let mut up = strut * 7 / 10;
            let mut down = strut * 3 / 10;
            let mut pos = i;
            let mut end = start;
            // Keep relative paragraph starts until the row baseline has been
            // chosen. A normal p-column is top-aligned, while a short stack
            // is a TeX vbox with its reference point on the last baseline.
            let mut offsets = Vec::new();
            while pos < rows.len()
                && ps[rows[pos].paragraph]
                    .slide_cell
                    .as_ref()
                    .is_some_and(|v| v.row == number)
            {
                let first_line = pos;
                let first_cell = ps[rows[pos].paragraph].slide_cell.as_ref().unwrap();
                let column = first_cell.index;
                let stack = first_cell.stack;
                let initial = offsets.len();
                let mut dy = 0;
                let mut depth = 0;
                let mut ascent = 0;
                while let Some(r) = rows.get(pos) {
                    let p = &ps[r.paragraph];
                    if !p
                        .slide_cell
                        .as_ref()
                        .is_some_and(|v| v.row == number && v.index == column)
                    {
                        break;
                    }
                    let (rise, fall) = (r.up, r.down);
                    let first = pos == first_line;
                    let new = first || end != r.paragraph;
                    if first {
                        ascent = rise;
                    } else if !new {
                        dy += r.baseline.saturating_sub(rows[pos - 1].baseline);
                    } else if stack {
                        dy += depth + rise + em(3. * PT as f32);
                    } else {
                        let line_pitch = p.line_pitch.map_or(pitch, |v| u64::from(v.get()));
                        dy += if depth + rise > line_pitch {
                            depth + rise + em(PT as f32)
                        } else {
                            line_pitch
                        };
                    }
                    if new {
                        offsets.push(dy as i64);
                    }
                    depth = fall;
                    end = r.paragraph;
                    pos += 1;
                }
                if stack {
                    for offset in &mut offsets[initial..] {
                        *offset -= dy as i64;
                    }
                    up = up.max(ascent + dy);
                    down = down.max(depth);
                } else {
                    up = up.max(ascent);
                    down = down.max(dy + depth.max(strut * 3 / 10));
                }
            }
            down = down.max((strut * 3 / 10).saturating_add_signed(extra));
            height += em(a + above + b) + up;
            for (i, (p, offset)) in ps[start..=end].iter_mut().zip(offsets).enumerate() {
                let baseline = height.saturating_add_signed(offset);
                p.slide_format.as_mut().unwrap().baseline = baseline.min(u32::MAX as u64) as u32;
                let above_base = (up as i64 + offset) as f32 * 0.001;
                let cell = p.slide_cell.as_mut().unwrap();
                for rule in &mut cell.rules {
                    rule.y = -above_base;
                    rule.height = (up + down) as f32 * 0.001;
                }
                if i == 0 {
                    let ink = p
                        .colors
                        .first()
                        .filter(|(n, _)| *n == 0)
                        .map_or([0; 3], |v| v.1);
                    for (y, h) in [
                        (-above_base - b - above, above),
                        ((down as i64 - offset) as f32 * 0.001 + c, below),
                    ] {
                        if h > 0. {
                            cell.rules.push(SlideLayer {
                                x: cell.left,
                                y,
                                width: cell.width,
                                height: h,
                                radii: [0.; 2],
                                ink,
                                transition: None,
                            });
                        }
                    }
                }
            }
            height +=
                down.saturating_add_signed(extra.min(0)) + em(c + below + d) + em(space_after);
            i = pos;
        }
        super::super::table::record(
            &mut ps[first..=last],
            em_pt as f32 * scale,
            pitch as f32 * 0.001,
        );
        // LaTeX's default [c] alignment uses a vcenter on the math axis.
        let up = (height / 2 + axis).min(height);
        let lead = if self.depth + up > pitch {
            self.depth + up + 996
        } else {
            pitch
        };
        let mut skip = i64::from(flow.before) + std::mem::take(&mut self.initial);
        let center = matches!(flow.side, 'c' | 'r');
        let (list_gap, shrink_gap) = if flow.class == 11000 {
            (8966, 4981)
        } else {
            (7970, 3985)
        };
        if center && self.side != flow.side {
            skip += list_gap as i64;
            self.shrink += shrink_gap;
        }
        if flow.column.is_none() {
            skip += i64::from(flow.spacing.parskip);
        }
        self.base = (self.base + self.after + lead).saturating_add_signed(skip);
        self.shrink += self.after_shrink;
        if let Some((gap, amount)) = self.below_display.take() {
            self.base += gap;
            self.shrink += amount;
        }
        self.depth = height - up;
        self.after = if center { list_gap } else { 0 };
        self.after_shrink = if center { shrink_gap } else { 0 };
        self.side = flow.side;
        self.level = 0;
        for (j, p) in ps[first..=last].iter_mut().enumerate() {
            let st = p.slide_format.as_mut().unwrap();
            st.baseline =
                (self.base.saturating_sub(up) + u64::from(st.baseline)).min(u32::MAX as u64) as u32;
            if let Some(v) = shrink.get_mut(first + j) {
                *v = self.shrink;
            }
        }
    }
}
