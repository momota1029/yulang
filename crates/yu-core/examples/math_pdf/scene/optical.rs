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
        let roman_glyph = |id: usize| match self.nodes.get(id)?.item {
            Item::Leaf(Mark::Glyph(face, slot, 1000, super::Cluster::Single)) => width(face, slot),
            _ => None,
        };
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
                // TeX puts a digit or upright Greek nucleus directly on
                // the line. Its attached scripts move with its right
                // edge, but their boxes are not themselves expanded.
                Item::Pair(left, right)
                    if left.x == 0 && left.y == 0 && right.y != 0 && right.x > 0 =>
                {
                    let (base, upper) = match self.nodes.get(left.id).map(|node| &node.item) {
                        Some(Item::Pair(a, b))
                            if a.x == 0 && a.y == 0 && b.y < 0 && right.y > 0 && b.x == right.x =>
                        {
                            (a.id, Some(*b))
                        }
                        _ => (left.id, None),
                    };
                    if let Some(roman) = roman_glyph(base)
                        && roman.1 == right.x as u32
                    {
                        let Some(edge) = x.checked_add(roman.1) else {
                            return Vec::new();
                        };
                        result.push(MathFragment {
                            id: base,
                            x,
                            y: 0,
                            roman: Some(roman),
                        });
                        for placement in upper.into_iter().chain([right]) {
                            result.push(MathFragment {
                                id: placement.id,
                                x: edge,
                                y: placement.y,
                                roman: None,
                            });
                        }
                        continue;
                    }
                    None
                }
                _ => roman_glyph(id),
            };
            result.push(MathFragment { id, x, y: 0, roman });
        }
        result
    }
}

#[test]
fn scripts_follow_the_expanded_nucleus_as_opaque_boxes() {
    use super::{Cluster, Node, Placement};
    let mut scene = Scene::default();
    let at = |id, x, y| Placement { id, x, y };
    let glyph = |slot, size| Item::Leaf(Mark::Glyph(0, slot, size, Cluster::Single));
    for (item, leaves) in [
        (glyph(0, 1000), 1),
        (glyph(1, 700), 1),
        (Item::Pair(at(0, 0, 0), at(1, 500, -350)), 2),
        (Item::Pair(at(2, 0, 0), at(1, 500, 200)), 3),
        (Item::Pair(at(0, 0, 0), at(1, 480, 200)), 2),
        (Item::Pair(at(3, 0, 0), at(0, 960, 0)), 4),
    ] {
        scene.nodes.push(Node { item, leaves });
    }
    let list = |id| {
        scene
            .horizontal_list(id, |_, _| Some(('2', 500)))
            .iter()
            .map(|p| (p.id, p.x, p.y, p.roman.is_some()))
            .collect::<Vec<_>>()
    };
    assert_eq!(list(2), [(0, 0, 0, true), (1, 500, -350, false)]);
    assert_eq!(
        list(5),
        [
            (0, 0, 0, true),
            (1, 500, -350, false),
            (1, 500, 200, false),
            (0, 960, 0, true)
        ]
    );
    // Other displaced pairs are single, non-expanding objects.
    assert_eq!(list(4), [(4, 0, 0, false)]);
}
