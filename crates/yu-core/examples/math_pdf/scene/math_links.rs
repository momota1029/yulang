//! Sparse links inside math boxes. A cached or wrapped expression may
//! place the same drawing at different offsets. Share the drawing tree
//! and enumerate hit rectangles only for the boxes that reach the page.
use super::{Item, Node, Placement};
use std::collections::BTreeMap;
use yu_core::typeset::pdf::mixed::{ObjectFolio, ObjectLink};

enum Link {
    Number(ObjectLink),
    Children(Placement, Option<Placement>),
}

#[derive(Default)]
pub(super) struct Links(BTreeMap<usize, Link>);

impl Links {
    pub(super) fn contains(&self, id: usize) -> bool {
        self.0.contains_key(&id)
    }

    pub(super) fn linked_box(
        &mut self,
        nodes: &mut Vec<Node>,
        spec: &str,
        paragraph: usize,
        color: Option<[u8; 3]>,
        folio_face: Option<usize>,
    ) -> Result<(), &'static str> {
        let mut fields = spec.split_whitespace();
        let id: usize = fields
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or("invalid linked box")?;
        let child = nodes.get(id).ok_or("missing linked box")?;
        let mut metric = || {
            fields
                .next()
                .and_then(|s| s.parse::<u32>().ok())
                .ok_or("invalid link dimensions")
        };
        let (width, up, down) = (metric()?, metric()?, metric()?);
        let folio = if let Some(face) = folio_face {
            let (size, gap, reserve) = (metric()?, metric()?, metric()?);
            if !(1..=2000).contains(&size) || gap > 1000 || !(1..=10000).contains(&reserve) {
                return Err("invalid math page slot");
            }
            Some(ObjectFolio {
                face,
                size: size as f32,
                gap: gap as f32,
                width: reserve as f32,
                baseline: up as f32,
                ink: color,
            })
        } else {
            None
        };
        if fields.next().is_some()
            || width == 0
            || up.saturating_add(down) == 0
            || self.0.contains_key(&id)
        {
            return Err("invalid or nested math link");
        }
        let link = ObjectLink {
            paragraph,
            x: 0.,
            y: -(up as f32),
            width: width as f32,
            height: up as f32 + down as f32,
            folio,
        };
        self.0.insert(nodes.len(), Link::Number(link));
        nodes.push(Node {
            leaves: child.leaves,
            item: match color {
                Some(c) => Item::Paint(id, c),
                None => Item::Shift(Placement { id, x: 0, y: 0 }),
            },
        });
        Ok(())
    }

    pub(super) fn inherit(&mut self, nodes: &[Node]) {
        if self.0.is_empty() {
            return;
        }
        let Some(node) = nodes.last() else {
            return;
        };
        let linked = |p: Placement| self.0.contains_key(&p.id).then_some(p);
        let (left, right) = match node.item {
            Item::Shift(p) => (linked(p), None),
            Item::Paint(id, _) => (linked(Placement { id, x: 0, y: 0 }), None),
            Item::Pair(a, b) => (linked(a), linked(b)),
            _ => return,
        };
        let edge = match (left, right) {
            (None, None) => return,
            (None, Some(b)) => Link::Children(b, None),
            (Some(a), b) => Link::Children(a, b),
        };
        self.0.insert(nodes.len() - 1, edge);
    }

    pub(super) fn placed(&self, root: usize) -> Vec<ObjectLink> {
        let mut result = Vec::new();
        let Some(top) = self.0.get(&root) else {
            return result;
        };
        let mut stack = vec![(top, 0i64, 0i64)];
        while let Some((link, x, y)) = stack.pop() {
            match link {
                Link::Number(n) => result.push(ObjectLink {
                    x: n.x + x as f32,
                    y: n.y + y as f32,
                    ..*n
                }),
                Link::Children(a, b) => {
                    for p in b.iter().chain(std::iter::once(a)) {
                        stack.push((&self.0[&p.id], x + i64::from(p.x), y + i64::from(p.y)));
                    }
                }
            }
        }
        result
    }
}

#[test]
fn a_shared_number_follows_each_placement_and_inherits_the_link_ink() {
    let mut nodes = vec![Node {
        item: Item::Blank,
        leaves: 1,
    }];
    let mut links = Links::default();
    links
        .linked_box(&mut nodes, "0 400 450 130", 7, Some([20, 50, 100]), None)
        .unwrap();
    assert!(matches!(nodes[1].item, Item::Paint(0, [20, 50, 100])));
    nodes.push(Node {
        item: Item::Pair(
            Placement {
                id: 1,
                x: -30,
                y: 110,
            },
            Placement {
                id: 1,
                x: 700,
                y: -500,
            },
        ),
        leaves: 2,
    });
    links.inherit(&nodes);
    nodes.push(Node {
        item: Item::Shift(Placement {
            id: 2,
            x: 250,
            y: -200,
        }),
        leaves: 2,
    });
    links.inherit(&nodes);
    let placed = links.placed(3);
    assert_eq!(placed.len(), 2);
    assert_eq!((placed[0].x, placed[0].y), (220., -540.));
    assert_eq!((placed[1].x, placed[1].y), (950., -1150.));
    assert!(
        placed
            .iter()
            .all(|l| l.paragraph == 7 && l.width == 400. && l.height == 580.)
    );
    assert!(links.placed(0).is_empty());
    assert_eq!(links.placed(1)[0].y, -450.);
}

#[test]
fn malformed_and_nested_areas_cannot_enter_the_drawing() {
    let mut nodes = vec![Node {
        item: Item::Blank,
        leaves: 1,
    }];
    let mut links = Links::default();
    for spec in [
        "1 20 20 0",
        "0 10 -1 0",
        "0 0 10 0",
        "0 100 0 0",
        "0 10 5",
        "0 20 15 0 extra",
    ] {
        assert!(
            links.linked_box(&mut nodes, spec, 4, None, None).is_err(),
            "{spec}"
        );
    }
    assert_eq!(nodes.len(), 1);
    links
        .linked_box(&mut nodes, "0 10 5 0", 4, None, None)
        .unwrap();
    assert!(
        links
            .linked_box(&mut nodes, "1 10 5 0", 5, None, None)
            .is_err()
    );
    for spec in ["0 10 5 0", "0 10 5 0 0 100 1500", "0 10 5 0 700 100 0"] {
        assert!(
            links
                .linked_box(&mut nodes, spec, 4, None, Some(6))
                .is_err()
        );
    }
    assert_eq!(nodes.len(), 2);
    links
        .linked_box(&mut nodes, "0 10 5 1 700 100 1500", 4, None, Some(6))
        .unwrap();
    assert_eq!(nodes.len(), 3);
    let note = links.placed(2)[0].folio.unwrap();
    assert_eq!(
        (note.face, note.size, note.gap, note.baseline),
        (6, 700., 100., 5.)
    );
}
