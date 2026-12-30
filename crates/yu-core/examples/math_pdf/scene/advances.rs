//! Measure horizontal inline math in the original units of a TeX font.
//! The drawing stream places nodes in thousandths of an em. Summing the
//! rounded advances of every atom can change the winning TeX line break.
use super::{Cluster, Item, Mark, Node, Paragraph, Scene, Table};

#[derive(Clone, Copy)]
struct Advance {
    edge: i32,
    width: f64,
}

impl Advance {
    fn beside(left: Option<Self>, x: i32, right: Self) -> Option<Self> {
        let origin = if let Some(left) = left {
            // An explicit or automatic thin space between atoms. Larger
            // elastic glue at binary and relation cuts is measured by the
            // paragraph composer, which also drops it at a line break.
            let gap = match x.checked_sub(left.edge)? {
                0 => 0.,
                167 => 1000. / 6.,
                _ => return None,
            };
            left.width + gap
        } else {
            // A stacked subformula supplies its own measured advance.
            f64::from(x)
        };
        Some(Self {
            edge: x.checked_add(right.edge)?,
            width: origin + right.width,
        })
    }

    fn read(node: &Node, prior: &[Option<Self>], tables: &[Table], design: usize) -> Option<Self> {
        match node.item {
            Item::Leaf(Mark::Glyph(face, slot, 1000, Cluster::Single)) => {
                let width = tables.get(face)?.inline_advance(slot, design)?;
                Some(Self {
                    edge: width.round() as i32,
                    width,
                })
            }
            Item::Blank => Some(Self { edge: 0, width: 0. }),
            Item::Shift(pos) if pos.x == 0 => prior[pos.id],
            Item::Paint(id, _) => prior[id],
            Item::Pair(a, b) if a.x == 0 && a.y == 0 && b.y == 0 && b.x > 0 => {
                Self::beside(prior[a.id], b.x, prior[b.id]?)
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
                    let a = Advance::read(&self.nodes[list.len()], list, tables, design);
                    list.push(a);
                }
                let a = list[obj.id]?;
                // An alternate alphabet, a stretched fence or a script
                // can intentionally use another logical width.
                (u32::try_from(a.edge).ok()? == obj.width).then_some(a.width as f32)
            })
        }
    }
}
