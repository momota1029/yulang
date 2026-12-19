//! Mask both ends of texture copies to keep fixed slide panels in place.
use crate::{Area, Op, Page, Rect};
use std::ops::Range;

pub(super) struct Panels(Vec<(Range<usize>, Rect)>);

impl Panels {
    pub fn on(page: &Page<'_>, area: &Area, paragraph: usize) -> Option<Self> {
        let mut obstacles = vec![];
        // Text keeps its position through all steps. Even a picture that
        // appears later reserves its rectangle. Only visible overlays can
        // share pixels with the body in this flattened image.
        let last = page.final_step;
        for p in &area.panels {
            if !p.wrap {
                if p.page == page.index {
                    return None;
                }
                continue;
            }
            if p.page != last {
                continue;
            }
            let paragraphs = p.first..p.end;
            // Leave edits inside a fixed panel to the compositor.
            if paragraphs.contains(&paragraph) {
                return None;
            }
            obstacles.push((
                paragraphs,
                Rect {
                    left: p.x as f32 / page.width_pt,
                    top: p.y as f32 / page.height_pt,
                    right: p.x.checked_add(p.width)? as f32 / page.width_pt,
                    bottom: p.y.checked_add(p.height)? as f32 / page.height_pt,
                },
            ));
        }
        obstacles.sort_by(|(_, a), (_, b)| a.left.total_cmp(&b.left));
        Some(Self(obstacles))
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn owns(&self, paragraph: usize) -> bool {
        self.0.iter().any(|(range, _)| range.contains(&paragraph))
    }

    // Same policy as the slide compositor: union overlapping rectangles
    // and choose the leftmost widest opening that spans the entire line.
    pub fn band(&self, line: Rect) -> (f32, f32, Option<f32>) {
        let mut cursor = line.left;
        let mut best = (cursor, cursor);
        let mut below = None;
        for (_, r) in &self.0 {
            if !line.intersects(*r) {
                continue;
            }
            if r.left - cursor > best.1 - best.0 + f32::EPSILON {
                best = (cursor, r.left);
            }
            cursor = cursor.max(r.right);
            below = Some(below.map_or(r.bottom, |v: f32| v.min(r.bottom)));
        }
        if line.right - cursor > best.1 - best.0 + f32::EPSILON {
            best = (cursor, line.right);
        }
        (best.0, best.1, below)
    }

    pub fn intersects(&self, area: Rect) -> bool {
        self.0.iter().any(|(_, r)| area.intersects(*r))
    }

    pub fn protect(&self, ops: &mut Vec<Op>) {
        if self.is_empty() {
            return;
        }
        for op in std::mem::take(ops) {
            let (rect, dy) = match op {
                Op::Clear(rect) => (rect, None),
                Op::Copy { from, left, top } => {
                    debug_assert_eq!(left, from.left);
                    (from, Some(top - from.top))
                }
                Op::Text { .. } => unreachable!("only the background is masked"),
            };
            let mut pieces = vec![rect];
            for &(_, obstacle) in &self.0 {
                pieces = subtract(pieces, obstacle);
                if let Some(shift) = dy.filter(|v| *v != 0.) {
                    pieces = subtract(pieces, obstacle.shifted(-shift));
                }
            }
            ops.extend(pieces.into_iter().map(|piece| match dy {
                Some(dy) => Op::Copy {
                    from: piece,
                    left: piece.left,
                    top: piece.top + dy,
                },
                None => Op::Clear(piece),
            }));
        }
    }
}

impl Rect {
    pub(super) fn shifted(self, dy: f32) -> Self {
        Self {
            top: self.top + dy,
            bottom: self.bottom + dy,
            ..self
        }
    }

    fn intersects(self, other: Rect) -> bool {
        self.left < other.right
            && other.left < self.right
            && self.top < other.bottom
            && other.top < self.bottom
    }
}

fn subtract(rects: Vec<Rect>, obstacle: Rect) -> Vec<Rect> {
    let mut parts = vec![];
    for r in rects {
        if !r.intersects(obstacle) {
            parts.push(r);
            continue;
        }
        let middle = Rect {
            top: r.top.max(obstacle.top),
            bottom: r.bottom.min(obstacle.bottom),
            ..r
        };
        if middle.top > r.top {
            parts.push(Rect {
                bottom: middle.top,
                ..r
            });
        }
        if obstacle.left > r.left {
            parts.push(Rect {
                right: obstacle.left,
                ..middle
            });
        }
        if obstacle.right < r.right {
            parts.push(Rect {
                left: obstacle.right,
                ..middle
            });
        }
        if middle.bottom < r.bottom {
            parts.push(Rect {
                top: middle.bottom,
                ..r
            });
        }
    }
    parts
}
