//! Adjacent minipages own their own line measure and a shared vertical
//! box. Compose inner pairs first. The outer pager may move a complete
//! pair, preserving individual glyphs, anchors, and source ranges.
use super::super::runs::Shaped;
use super::{BlockStyle, Error, PageStyle, Paragraph, Row, table::Placement};
use std::collections::BTreeMap;

#[derive(Default, Clone, Copy, PartialEq)]
pub(super) struct Pane {
    pub x: f32,
    pub width: f32,
}
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Pair {
    first: usize,
    pub outer_skip: f32,
    pub outer_size: u8,
    middle: Option<usize>,
    bounds: Pane,
    left: f32,
    right: f32,
    align: char,
    centered: bool,
    rule: bool,
    fixed: bool,
}

/// Bounded values shared by layout and LaTeX export. A zero second
/// width denotes a single pane. For a centered pane the rule is a
/// surrounding frame, while a pair can have a vertical separator.
#[derive(Clone, Copy)]
pub struct PaneSpec {
    pub align: char,
    pub left: u16,
    pub right: u16,
    pub centered: bool,
    pub rule: bool,
    pub fixed: bool,
}

impl PaneSpec {
    pub fn read(text: &str, single: bool) -> Result<Self, &'static str> {
        let mut fields = text.split_ascii_whitespace();
        let align = match fields.next() {
            Some("t") => 't',
            Some("c") => 'c',
            Some("b") => 'b',
            _ => return Err("invalid minipage alignment"),
        };
        if single && fields.clone().next().is_none() {
            return Ok(Self {
                align,
                left: 10000,
                right: 0,
                centered: false,
                rule: false,
                fixed: false,
            });
        }
        let mut next = || {
            fields
                .next()
                .and_then(|s| s.parse::<u16>().ok())
                .ok_or("invalid minipage")
        };
        let left = next()?;
        let right = if single { 0 } else { next()? };
        let rule = next()?;
        let fixed = if single { 0 } else { next()? };
        if left < 200
            || !single && right < 200
            || u32::from(left) + u32::from(right) > 10000
            || rule > 1
            || fixed > 1
            || fields.next().is_some()
        {
            return Err("invalid minipage widths");
        }
        Ok(Self {
            align,
            left,
            right,
            centered: single,
            rule: rule == 1,
            fixed: fixed == 1,
        })
    }
}

impl Pair {
    pub fn read(first: usize, spec: PaneSpec, bounds: Pane) -> Result<Self, &'static str> {
        let left = bounds.width * f32::from(spec.left) / 10000.;
        let right = bounds.width * f32::from(spec.right) / 10000.;
        if left < 5. || spec.right > 0 && right < 5. {
            return Err("minipage too narrow");
        }
        Ok(Self {
            first,
            outer_skip: 0.,
            outer_size: 0,
            middle: None,
            bounds,
            left,
            right,
            centered: spec.centered,
            rule: spec.rule,
            fixed: spec.fixed,
            align: spec.align,
        })
    }
    pub fn other(&mut self, index: usize) -> Result<(), &'static str> {
        if self.right == 0. || self.middle.replace(index).is_some() {
            return Err("repeated minipage separator");
        }
        Ok(())
    }
    fn first_pane(&self) -> Pane {
        let inset = if self.centered {
            (self.bounds.width - self.left) * 0.5
        } else {
            0.
        };
        Pane {
            x: self.bounds.x + inset,
            width: self.left,
        }
    }
    pub fn current(&self) -> Pane {
        if self.middle.is_none() {
            self.first_pane()
        } else {
            Pane {
                x: self.bounds.x + self.bounds.width - self.right,
                width: self.right,
            }
        }
    }
    pub fn close(
        self,
        end: usize,
        single: bool,
        blocks: &mut BTreeMap<usize, BlockStyle>,
    ) -> Result<(), &'static str> {
        if single != (self.right == 0.) {
            return Err("mismatched minipage ending");
        }
        let Some(mid) = self.middle.or_else(|| single.then_some(end)) else {
            return Err("expected a second minipage");
        };
        for i in self.first..end {
            let pane = if i < mid {
                self.first_pane()
            } else {
                self.current()
            };
            blocks.entry(i).or_default().pane.get_or_insert(pane);
        }
        if self.first < mid && (single || mid < end) {
            blocks
                .entry(self.first)
                .or_default()
                .pairs
                .push((self, end));
        }
        Ok(())
    }
}

// Placement relative to the combined box, applied only after the page
// cut. Thus a vertically centered right pane may start above the left.
#[derive(Clone)]
pub(in super::super) struct Position {
    pub dx: f32,
    pub dy: i64,
    pub relative: i64,
    pub up: u64,
    pub down: u64,
    pub centered: bool,
    pub rules: Vec<(f32, f32, f32, f32)>,
}

fn metrics(rows: &[Row]) -> (u64, u64) {
    (rows[0].up, rows.last().map_or(0, |r| r.baseline + r.down))
}
fn mp(x: f32) -> u64 {
    (x * 1000.).round() as u64
}

// In a fixed box TeX can shrink a smallskip or medskip by up to
// one third. Account only for space above the next block, leaving
// the ink rectangles and the pitch within a paragraph unchanged.
fn fit_skips(part: &mut [Row], ps: &[Paragraph], available: u64) {
    let need = metrics(part).1.saturating_sub(available);
    if need == 0 {
        return;
    }
    let gaps: Vec<_> = part
        .windows(2)
        .map(|r| {
            if r[0].paragraph == r[1].paragraph {
                return 0;
            }
            let space = ps[r[1].paragraph].composition.gap.max(0) as u64;
            let clear = r[1]
                .baseline
                .saturating_sub(r[0].baseline + r[0].down + r[1].up);
            clear.min(space / 3)
        })
        .collect();
    let total = gaps.iter().sum::<u64>();
    if need > total {
        return;
    }
    let mut used = 0u64;
    for (r, gap) in part[1..].iter_mut().zip(gaps) {
        used += gap;
        r.baseline -= (u128::from(need) * u128::from(used) / u128::from(total)) as u64;
    }
}
impl PageStyle {
    // chain() joins adjacent baselines, so it cannot see the glue
    // outside the first and last lines. Include that glue in the box
    // itself, even when it is the very first thing on a sheet.
    fn pane_metrics(&self, rows: &[Row], ps: &[Paragraph]) -> (u64, u64) {
        let (mut up, mut down) = metrics(rows);
        let top = &rows[0];
        let first = &ps[top.paragraph];
        let style = &first.composition;
        if top.table.as_ref().is_none_or(|t| t.parallel.is_none()) {
            if style.listing_title.is_some() {
                up += mp(9. * super::PT);
            } else if style.listing_line == Some(true) {
                up += mp(style.parskip);
                if super::super::callout::listing_rules(first).0 {
                    // lst@frameInit backs up one pitch minus the height
                    // of the rule, then adds lineskip and the rule box.
                    let pitch = first.line_pitch.map_or(0, |n| u64::from(n.get()));
                    let margin = mp(3.4 * super::PT);
                    if pitch > margin {
                        up = (up + 2 * margin + mp(self.line_skip())).saturating_sub(pitch);
                    } else {
                        up += margin;
                    }
                }
            }
        }
        let bottom = rows.last().unwrap();
        let last = &ps[bottom.paragraph];
        if bottom.table.as_ref().is_none_or(|t| t.parallel.is_none())
            && last.composition.listing_line.is_some()
        {
            let rule = super::super::callout::listing_rules(last).1;
            down += mp((if rule { 9.4 } else { 6. }) * super::PT);
        }
        (up, down)
    }

    pub(super) fn pairs(
        &self,
        rows: &mut [Row],
        ps: &[Paragraph],
        shaped: &[Shaped],
        capacity: u64,
    ) -> Result<(), Error> {
        for first in (0..rows.len()).rev() {
            let p = rows[first].paragraph;
            if first > 0 && rows[first - 1].paragraph == p {
                continue;
            }
            for &(pair, end) in &ps[p].composition.pairs {
                let mid = rows.partition_point(|r| r.paragraph < pair.middle.unwrap_or(end));
                let end = rows.partition_point(|r| r.paragraph < end);
                if mid <= first || (end <= mid && pair.right > 0.) {
                    continue;
                }
                let (left, right) = rows[first..end].split_at_mut(mid - first);
                for part in [&mut *left, &mut *right]
                    .into_iter()
                    .filter(|rows| !rows.is_empty())
                {
                    part[0].baseline = 0;
                    self.chain(part, ps, shaped, capacity, false)?;
                }
                if pair.fixed && pair.align == 't' {
                    let rise = mp(self.top_skip).max(left[0].up).max(right[0].up);
                    let available = capacity.saturating_sub(rise);
                    fit_skips(left, ps, available);
                    fit_skips(right, ps, available);
                    if metrics(left).1.max(metrics(right).1) > available {
                        continue;
                    }
                }
                let (la, ld) = self.pane_metrics(left, ps);
                let (ra, rd) = if right.is_empty() {
                    (la, ld)
                } else {
                    self.pane_metrics(right, ps)
                };
                let (delta_l, delta_r) = match pair.align {
                    't' => (0i64, 0i64),
                    'b' => (-(ld as i64), -(rd as i64)),
                    _ => ((la as i64 - ld as i64) / 2, (ra as i64 - rd as i64) / 2),
                };
                // \fbox adds \fboxsep and \fboxrule on all sides.
                // The declared measure refers to the inner minipage.
                let framed = pair.centered && pair.rule;
                let pad = if framed {
                    mp(3.4 * self.tex_point()) as i64
                } else {
                    0
                };
                let top = (delta_l - la as i64).min(delta_r - ra as i64) - pad;
                let bottom = (delta_l + ld as i64).max(delta_r + rd as i64) + pad;
                let height = (bottom - top) as u64;
                // Leave an overfull pair breakable. Never discard a line
                // merely because a requested fixed height was too small.
                if height > capacity {
                    continue;
                }
                let rise = match pair.align {
                    't' => (-top) as u64,
                    'b' => height - pad as u64,
                    _ => (height / 2 + mp(0.25 * self.em)).min(height),
                };
                let depth = if pair.fixed {
                    capacity.saturating_sub(mp(self.top_skip).max(rise))
                } else {
                    height - rise
                };
                let main_offset = delta_l - top - rise as i64
                    + left[0]
                        .table
                        .as_ref()
                        .map_or(0, |t| t.parallel.as_ref().map_or(t.offset, |p| p.dy));
                let mut first_row = true;
                for (part, delta) in [(left, delta_l), (right, delta_r)] {
                    for row in part {
                        let place = row
                            .table
                            .get_or_insert_with(|| Box::new(Placement::graph(false, 0)));
                        let old = place.parallel.take();
                        let dy = delta - top - rise as i64
                            + row.baseline as i64
                            + old.as_ref().map_or(place.offset, |v| v.dy);
                        let (up, down) = place.label.unwrap_or((row.up, row.down));
                        let mut physical = old.unwrap_or(Position {
                            dx: 0.,
                            dy: 0,
                            relative: 0,
                            up,
                            down,
                            centered: false,
                            rules: Vec::new(),
                        });
                        physical.dy = dy;
                        physical.centered = pair.centered;
                        if first_row && framed {
                            let edge = pad as f32 / 1000.;
                            let stroke = 0.4 * self.tex_point();
                            let x = pair.first_pane().x - edge;
                            let y = -(rise as i64 + dy) as f32 / 1000.;
                            let w = pair.left + 2. * edge;
                            let h = height as f32 / 1000.;
                            for top in [y, y + h - stroke] {
                                physical.rules.push((x + w * 0.5, top, w, stroke));
                            }
                            for center in [x + stroke * 0.5, x + w - stroke * 0.5] {
                                physical
                                    .rules
                                    .push((center, y + stroke, stroke, h - 2. * stroke));
                            }
                        } else if first_row && pair.rule {
                            let x =
                                pair.bounds.x + (pair.left + pair.bounds.width - pair.right) * 0.5;
                            let h = if pair.fixed {
                                self.height
                            } else {
                                height as f32 / 1000.
                            };
                            physical.rules.push((
                                x,
                                -(rise as i64 + dy) as f32 / 1000.,
                                0.04 * self.em,
                                h,
                            ));
                        }
                        physical.relative = dy - main_offset;
                        place.offset = 0;
                        place.parallel = Some(physical);
                        place.continuation = !first_row;
                        place.first = false;
                        place.last = false;
                        row.locked = !first_row;
                        first_row = false;
                        row.up = rise;
                        row.down = depth;
                    }
                }
            }
        }
        Ok(())
    }
}
