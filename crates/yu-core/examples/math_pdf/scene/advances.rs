//! Measure horizontal math in the original units of a TeX font.
//! The drawing stream places nodes in thousandths of an em. Summing the
//! rounded advances of every atom can change the winning TeX line break.
use super::{Cluster, Item, Mark, Node, Paragraph, Scene, Table};

#[derive(Clone, Copy)]
struct Advance {
    edge: i32,
    width: f64,
    size: u16,
}

// Standard LaTeX text/script pairs. The optical design alone cannot
// distinguish 10 and 10.95 pt, but their script scales differ.
fn script(design: usize, size: u16) -> Option<(usize, f64, f64)> {
    Some(match (design, size) {
        (1, 833) => (0, 6., 5.),
        (2, 714) => (0, 7., 5.),
        (3, 750) => (1, 8., 6.),
        (4, 667) => (1, 9., 6.),
        (5, 700) => (2, 10., 7.),
        (5, 731) => (3, 10.95, 8.),
        (6, 667) => (3, 12., 8.),
        _ => return None,
    })
}

impl Advance {
    fn beside(left: Option<Self>, x: i32, right: Self) -> Option<Self> {
        let origin = if let Some(left) = left {
            if left.size != right.size {
                return None;
            }
            // Inside an intact formula these skips keep their natural
            // widths. At a breakable inline operator the composer instead
            // gets separate boxes and drops the skip at a line break.
            let gap = match x.checked_sub(left.edge)? {
                0 => 0.,
                _ if right.size != 1000 => return None,
                167 => 1000. / 6.,
                222 => 4000. / 18.,
                278 => 5000. / 18.,
                _ => return None,
            };
            left.width + gap
        } else if right.size == 1000 {
            // A stacked subformula supplies its own measured advance.
            f64::from(x)
        } else {
            return None;
        };
        Some(Self {
            edge: x.checked_add(right.edge)?,
            width: origin + right.width,
            size: right.size,
        })
    }

    fn read(
        nodes: &[Node],
        prior: &[Option<Self>],
        tables: &[Table],
        design: usize,
    ) -> Option<Self> {
        match nodes[prior.len()].item {
            Item::Leaf(Mark::Glyph(face, slot, size, Cluster::Single)) => {
                let (font, base, points) = if size == 1000 {
                    (design, 1., 1.)
                } else {
                    script(design, size)?
                };
                let width = tables.get(face)?.inline_advance(slot, font)?;
                Some(Self {
                    edge: (width.round() * f64::from(size) / 1000.).round() as i32,
                    width: width * points / base,
                    size,
                })
            }
            Item::Blank => Some(Self {
                edge: 0,
                width: 0.,
                size: 1000,
            }),
            Item::Shift(pos) if pos.x == 0 => prior[pos.id],
            Item::Paint(id, _) => prior[id],
            Item::Pair(a, b) if a.x == 0 && a.y == 0 && b.y == 0 && b.x > 0 => {
                Self::beside(prior[a.id], b.x, prior[b.id]?)
            }
            Item::Pair(a, b) if a.x == 0 && a.y == 0 && b.x > 0 && b.y != 0 => {
                // One horizontal script on a single glyph. Verify both
                // the rounded offset of the script and the drawing's
                // full width, including the 0.5pt \scriptspace.
                let Item::Leaf(Mark::Glyph(face, slot, 1000, Cluster::Single)) = nodes[a.id].item
                else {
                    return None;
                };
                let main = prior[a.id]?;
                let small = prior[b.id]?;
                let (_, base, _) = script(design, small.size)?;
                let italic = if b.y > 0 {
                    tables.get(face)?.inline_italic(slot, design)?
                } else {
                    0.
                };
                if b.x != main.edge - italic.round() as i32 {
                    return None;
                }
                Some(Self {
                    edge: b
                        .x
                        .checked_add(small.edge)?
                        .checked_add((500_f64 / base).round() as i32)?,
                    width: main.width - italic + small.width + 500. / base,
                    size: 1000,
                })
            }
            _ => None,
        }
    }
}

impl Scene {
    pub(super) fn inline_advances(&self, paragraphs: &mut [Paragraph], tables: &[Table]) {
        let Some(style) = self.book.as_ref().and_then(|b| b.composition.as_ref()) else {
            return;
        };
        // Scene IDs are topologically ordered. Process each shared node
        // at most once per design, without recursing down long formulae.
        let mut cache: [_; 7] = std::array::from_fn(|_| Vec::new());
        for p in paragraphs {
            p.measure_inline_math(style, |obj, design| {
                let list = &mut cache[design];
                self.nodes.get(obj.id)?;
                while list.len() <= obj.id {
                    let a = Advance::read(&self.nodes, list, tables, design);
                    list.push(a);
                }
                let a = list[obj.id]?;
                // An alternate alphabet, a stretched fence or a script
                // can intentionally use another logical width.
                (a.size == 1000 && u32::try_from(a.edge).ok()? == obj.width)
                    .then_some(a.width as f32)
            })
        }
    }
}
