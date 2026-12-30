//! Roman glyphs on a formula's main horizontal list can expand together
//! with the prose. Keep scripts, stacked material and links intact.
use super::{Item, Mark, Paragraph, Scene, Table, math_links};
use yu_core::typeset::pdf::mixed::{MathFragment, book::BreakAlgorithm};

impl Scene {
    pub(super) fn inline_expansion(
        &self,
        paragraphs: &mut [Paragraph],
        tables: &[Table],
        links: &math_links::Links,
    ) {
        let Some(book) = self.book.as_ref() else {
            return;
        };
        if !book.breaks.is_some_and(|mode| {
            (mode.microtype.expansion || mode.microtype.protrusion)
                && mode.lines == BreakAlgorithm::Tex
        }) {
            return;
        }
        for p in paragraphs {
            if !p.article_ink || p.display_math || p.english.is_none() {
                continue;
            }
            let modern = p.lmodern;
            p.prepare_math_expansion(|object, size| {
                if links.contains(object.id) {
                    return Vec::new();
                }
                let bp = size.unwrap_or(book.settings.size);
                self.horizontal_list(object.id, |face, slot| {
                    tables.get(face)?.roman_advance(slot, bp, modern)
                })
            });
        }
    }

    fn horizontal_list(
        &self,
        root: usize,
        width: impl Fn(usize, usize) -> Option<(char, u32)>,
    ) -> Vec<MathFragment> {
        let mut result = Vec::new();
        let mut stack = vec![(root, 0_u32)];
        while let Some((id, x)) = stack.pop() {
            let Some(node) = self.nodes.get(id) else {
                return Vec::new();
            };
            let roman = match node.item {
                Item::Pair(left, right)
                    if left.x == 0 && left.y == 0 && right.y == 0 && right.x > 0 =>
                {
                    let Some(next) = x.checked_add(right.x as u32) else {
                        return Vec::new();
                    };
                    stack.push((right.id, next));
                    stack.push((left.id, x));
                    continue;
                }
                Item::Leaf(Mark::Glyph(face, slot, 1000, super::Cluster::Single)) => {
                    width(face, slot)
                }
                _ => None,
            };
            result.push(MathFragment { id, x, roman });
        }
        result
    }
}
