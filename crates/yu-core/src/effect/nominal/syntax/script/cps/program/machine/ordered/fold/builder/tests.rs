use super::*;
use std::cmp::Ordering::{Greater, Less};

fn tag(name: &str) -> Arc<Tag> {
    Arc::new(Tag {
        comparison: None,
        named: Box::default(),
        error: None,
        name: name.into(),
        grants: Box::default(),
    })
}

// Use the persistent single-edit rotation code as an independent reference.
fn insert(tree: &Layout<'_>, root: &V, order: Ordering, key: i64, value: i64) -> V {
    let pair = (&V::Small(key), &V::Small(value));
    if tree.empty(root) {
        return tree.make(1, 1, pair, root.clone(), root.clone());
    }
    let n = tree.node(root).unwrap();
    let V::Small(k) = n.item.0 else { panic!() };
    match key.cmp(k) {
        Equal => tree.make(n.height, n.size, pair, n.left.clone(), n.right.clone()),
        d if d == order => tree
            .balance(
                n.item,
                insert(tree, n.left, order, key, value),
                n.right.clone(),
            )
            .unwrap(),
        _ => tree
            .balance(
                n.item,
                n.left.clone(),
                insert(tree, n.right, order, key, value),
            )
            .unwrap(),
    }
}

fn shape(root: &V) -> String {
    let mut result = String::new();
    root.show(&mut result).unwrap();
    result
}

#[test]
fn private_rotations_match_persistent_insertions_in_both_orders() {
    let tree = Layout {
        empty: &tag("empty"),
        node: &tag("node"),
    };
    let empty = V::tagged(tree.empty.clone(), None);
    for order in [Less, Greater] {
        let mut expected = empty.clone();
        let mut actual = empty.clone();
        let mut counts = [0i64; 97];
        // Include all four pivot directions and several updates per key.
        let keys = (0usize..300).map(|i| (i * 29) % 97).collect::<Vec<_>>();
        for chunk in keys.chunks(19) {
            let mut builder = Builder::new(&tree, &actual);
            for &k in chunk {
                counts[k] += 1;
                expected = insert(&tree, &expected, order, k as i64, counts[k]);
                builder
                    .apply(V::Small(k as i64), order, PATH, |old| match old {
                        None => Some(V::Small(1)),
                        Some(V::Small(x)) => Some(V::Small(x + 1)),
                        _ => None,
                    })
                    .unwrap();
            }
            actual = builder.finish();
            assert_eq!(shape(&actual), shape(&expected));
        }
    }
}

#[test]
fn first_write_shares_the_untouched_subtree_and_failed_edits_leave_the_seed() {
    let tree = Layout {
        empty: &tag("empty"),
        node: &tag("node"),
    };
    let mut seed = V::tagged(tree.empty.clone(), None);
    for key in [2, 1, 3] {
        seed = insert(&tree, &seed, Less, key, key);
    }
    let before = shape(&seed);
    let mut builder = Builder::new(&tree, &seed);
    builder
        .apply(V::Small(1), Less, 2, |_| Some(V::Small(42)))
        .unwrap();
    builder
        .apply(V::Small(0), Less, 3, |_| Some(V::Small(7)))
        .unwrap();
    let updated = builder.finish();
    let old_right = tree.node(&seed).unwrap().right;
    let new_right = tree.node(&updated).unwrap().right;
    let (V::WideNode(old), V::WideNode(new)) = (old_right, new_right) else {
        panic!()
    };
    assert!(Rc::ptr_eq(old, new));
    assert_eq!(shape(&seed), before);
    for fail_on_value in [false, true] {
        let mut builder = Builder::new(&tree, &seed);
        builder
            .apply(V::Small(2), Less, 1, |_| Some(V::Small(20)))
            .unwrap();
        if fail_on_value {
            assert!(builder.apply(V::Small(1), Less, 2, |_| None).is_none());
        } else {
            assert!(
                builder
                    .apply(V::Small(0), Less, 2, |_| panic!("no budget at leaf"))
                    .is_none()
            );
        }
        drop(builder);
        assert_eq!(shape(&seed), before);
    }
}

#[test]
fn a_full_batch_preserves_the_old_root_across_publication_and_rollback() {
    let tree = Layout {
        empty: &tag("empty"),
        node: &tag("node"),
    };
    let seed = V::tagged(tree.empty.clone(), None);
    let mut builder = Builder::new(&tree, &seed);
    let mut n = 0;
    while !builder.full() {
        assert!(n < CAPACITY);
        let k = V::Small(n as i64);
        builder
            .apply(k.clone(), Less, PATH, |old| {
                assert!(old.is_none());
                Some(k)
            })
            .unwrap();
        n += 1;
    }
    let checkpoint = builder.finish();
    assert_eq!(tree.metrics(&checkpoint).unwrap().1, n as i64);
    let mut failed = Builder::new(&tree, &checkpoint);
    failed
        .apply(V::Small(-1), Less, PATH, |_| Some(V::Small(17)))
        .unwrap();
    assert!(failed.apply(V::Small(0), Less, PATH, |_| None).is_none());
    drop(failed);
    let mut next = Builder::new(&tree, &checkpoint);
    next.apply(V::Small(-1), Less, PATH, |old| {
        assert!(old.is_none());
        Some(V::Small(18))
    })
    .unwrap();
    let result = next.finish();
    assert_eq!(tree.metrics(&result).unwrap().1, n as i64 + 1);
    assert_eq!(tree.metrics(&checkpoint).unwrap().1, n as i64);
    assert!(tree.empty(&seed));
}

#[test]
fn fresh_pairs_match_persistent_shapes_and_recheck_depth() {
    let tree = Layout {
        empty: &tag("empty"),
        node: &tag("node"),
    };
    let empty = V::tagged(tree.empty.clone(), None);
    let rows: Vec<_> = (0i64..432).map(|i| [i - 45, (i * 29) % 97 - 53]).collect();
    for order in [Less, Greater] {
        let mut reference = empty.clone();
        for &[v, k] in &rows {
            reference = insert(&tree, &reference, order, k, v);
        }
        let result = Builder::fresh(&tree, &empty, &rows, 1, 0, order, PATH).unwrap();
        assert_eq!(shape(&result), shape(&reference));
        assert!(Builder::fresh(&tree, &empty, &rows, 1, 0, order, 5).is_none());
    }
}

#[test]
fn fresh_pairs_continue_with_a_shared_tree_at_the_limit() {
    let tree = Layout {
        empty: &tag("empty"),
        node: &tag("node"),
    };
    let empty = V::tagged(tree.empty.clone(), None);
    let rows: Vec<_> = (0..CAPACITY as i64).map(|i| [i, i + 1]).collect();
    let root = Builder::fresh(&tree, &empty, &rows, 0, 1, Less, PATH).unwrap();
    let mut next = Builder::new(&tree, &root);
    let rest = next
        .insert_pairs(&[[0, 33], [-1, 21]], 0, 1, Less, PATH)
        .unwrap();
    assert!(rest.is_empty());
    let updated = next.finish();
    assert_eq!(tree.metrics(&root).unwrap().1, CAPACITY as i64);
    assert_eq!(tree.metrics(&updated).unwrap().1, CAPACITY as i64 + 1);
    for (map, expected) in [(&root, 1), (&updated, 33)] {
        let mut budget = PATH;
        let Some(Target::Hit(n)) = tree.seek(map, Query::Integer(0), Less, &mut budget, |_, _| {})
        else {
            panic!("missing key at checkpoint");
        };
        assert!(matches!(n.item.1, V::Small(v) if *v == expected));
    }
}
