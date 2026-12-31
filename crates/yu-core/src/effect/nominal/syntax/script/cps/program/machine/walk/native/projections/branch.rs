//! Rebind the first row when a persistent update keeps every child.
//! Checking only the tag or the number of children is insufficient.
use super::*;

pub(super) struct Branch {
    name: Arc<str>,
    children: SmallVec<[Option<Root>; 4]>,
}

impl Branch {
    pub(super) fn shared(root: &V) -> Option<Self> {
        let (tag, fields) = root.plain_fields()?;
        if fields.len() > 16 || !fields.iter().any(Root::shared) {
            return None;
        }
        let mut children = SmallVec::new();
        for v in fields {
            children.push(match Root::of(v) {
                Some(child) => Some(child),
                None if matches!(Cell::input(v), Some(Cell::Scalar(_))) => None,
                _ => return None,
            });
        }
        Some(Self {
            name: tag.name.clone(),
            children,
        })
    }

    pub(super) fn covers(&self, row: &[Slot], owner: usize) -> bool {
        row.len() == self.children.len() + 2
            && row[0].tag > 0
            && row[1].tag == DATA
            && row[1].bits == reader::tuple_id(owner)
    }

    pub(super) fn refresh(&self, root: &V, rows: &mut [Slot]) -> bool {
        let Some((tag, fields)) = root.plain_fields() else {
            return false;
        };
        if fields.len() != self.children.len() || tag.name != self.name {
            return false;
        }
        let Some(first) = rows.get_mut(2..2 + fields.len()) else {
            return false;
        };
        // Validate before publishing even one scalar. A failed match
        // leaves this entry available for its original root.
        let mut fresh = SmallVec::<[Slot; 4]>::new();
        for ((child, v), &old) in self.children.iter().zip(fields.iter()).zip(first.iter()) {
            match (child, v) {
                (Some(w), v) if w.same(v) && old.tag == DATA => fresh.push(old),
                (None, v) => {
                    let Some(slot) = Cell::input(v)
                        .and_then(|x| x.number())
                        .and_then(Slot::scalar)
                    else {
                        return false;
                    };
                    fresh.push(slot);
                }
                _ => return false,
            }
        }
        first.copy_from_slice(&fresh);
        true
    }
}

#[test]
fn mixed_layout_rebinding_requires_the_same_allocations_and_releases_them() {
    let tag = super::super::super::tests::link_tag();
    let narrow = V::tagged_fields(tag.clone(), smallvec::smallvec![V::Small(1), V::Unit]);
    let wide = || {
        V::tagged_fields(
            tag.clone(),
            smallvec::smallvec![V::Small(2), V::Unit, V::Unit, V::Unit],
        )
    };
    let child = wide();
    let fields = |n, right: &V| smallvec::smallvec![narrow.clone(), V::Small(n), right.clone()];
    let old = V::Variant(
        Rc::new((tag.clone(), Some(V::tag_tuple(fields(2, &child))))),
        false,
    );
    let branch = Branch::shared(&old).unwrap();
    let mut row = [
        Slot { tag: 1, bits: 0 },
        Slot {
            tag: DATA,
            bits: reader::tuple_id(0),
        },
        Slot { tag: DATA, bits: 2 },
        Slot { tag: INT, bits: 2 },
        Slot { tag: DATA, bits: 3 },
    ];
    assert!(branch.covers(&row, 0));
    assert!(!branch.covers(&row, 1));
    let updated = V::tagged_fields(tag.clone(), fields(5, &child));
    assert!(branch.refresh(&updated, &mut row));
    assert_eq!(row[3].bits, 5);
    let distinct = V::tagged_fields(tag.clone(), fields(9, &wide()));
    assert!(!branch.refresh(&distinct, &mut row));
    assert_eq!(row[3].bits, 5);
    assert!(branch.refresh(&old, &mut row));
    assert_eq!(row[3].bits, 2);
    drop((old, updated, distinct, narrow, child));
    let Some(Root::Node(left)) = &branch.children[0] else {
        panic!()
    };
    let Some(Root::WideNode(right)) = &branch.children[2] else {
        panic!()
    };
    assert!(left.upgrade().is_none());
    assert!(right.upgrade().is_none());
}
