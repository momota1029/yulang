// Include the same Keys and Cursor as the archive. No alternative map
// implementation is used to simulate replay.
mod prefix {
    include!("../2027-01-02-inference-prefix/prefix.rs");
    pub mod frontier {
        include!("frontier.rs");
    }
}
use prefix::{
    Cursor, End, Keys, Origins,
    frontier::{Frontier, exact},
};

#[test]
fn repeated_bindings_keep_the_original_numbers() {
    let k = Keys::default();
    assert_eq!(k.observe_bind(&"root"), (u64::MAX, true));
    let f = Frontier::at_cut(&k);
    let table = ["root", "x", "y", "z"];
    assert_eq!(k.observe_bind(&"root"), (u64::MAX, false));
    assert!(f.commit(&k, &table, 1, 3));
    assert_eq!(k.observe_bind(&"y"), (u64::MAX - 2, false));
    assert!(f.commit(&k, &table, 3, 4));
    assert!(exact(&k, &table, 4, 4));
}

#[test]
fn reordered_after_a_miss_cannot_grant_the_next_guard() {
    let k = Keys::default();
    k.bind(&0);
    let f = Frontier::at_cut(&k);
    k.bind(&2);
    k.bind(&1);
    let before = k.borrow().clone();
    let expected = [0, 1, 2, 3, 4];
    for end in [5, 3, 5] {
        assert!(!f.commit(&k, &expected, 3, end));
        assert!(!exact(&k, &expected, 3, end));
        assert_eq!(*k.borrow(), before);
    }
}

#[test]
fn duplicates_collisions_and_bad_ranges_do_not_partially_install() {
    let k = Keys::default();
    k.bind(&0);
    let f = Frontier::at_cut(&k);
    for suffix in [
        vec![1, 2, 1],
        vec![1, 2, 0],
        vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 1],
    ] {
        let mut table = vec![0];
        table.extend(suffix);
        assert!(!f.commit(&k, &table, 1, table.len()));
        assert!(!exact(&k, &table, 1, table.len()));
        assert_eq!(k.borrow().len(), 1);
    }
    for (a, b) in [(1, 0), (0, 0), (2, 2), (1, 4)] {
        assert!(!f.commit(&k, &[0, 1], a, b));
        assert_eq!(k.borrow().len(), 1);
    }
    assert!(f.commit(&k, &[0, 1], 1, 2));
}

#[test]
fn replacing_the_map_or_mutating_a_prior_binding_invalidates_the_cut() {
    let mut keys = Keys::default();
    keys.bind(&0);
    let f = Frontier::at_cut(&keys);
    assert!(!f.accepts(&keys.clone(), &[0, 1], 1, 2));
    let delta = Keys::default();
    delta.bind(&7);
    keys.merge(&delta);
    assert!(!f.commit(&keys, &[0, 7, 1], 2, 3));
    assert!(!keys.borrow().contains_key(&1));
}

#[test]
fn sealing_the_tail_and_detecting_a_reset() {
    let mut keys = Keys::default();
    let mut values = Origins::default();
    values.push(7);
    let mut cursor = Cursor::default();
    let first = End::now(&keys, &values);
    cursor.advance(&keys, &values, first);
    keys.bind(&1);
    keys.bind(&2);
    let end = End::now(&keys, &values);
    cursor.advance(&keys, &values, end);
    let table = cursor.seal(&keys, &values).unwrap();
    assert_eq!(table.keys, [1, 2]);
    assert_eq!(table.compare(first, end, &keys, &values), [true, true]);
    keys.get_mut().clear();
    assert!(cursor.seal(&keys, &values).is_none());
}

#[test]
fn all_short_traces_agree_with_individual_binds() {
    for len in 0..=7 {
        for mut code in 0..4usize.pow(len) {
            let oracle = Keys::default();
            let candidate = Keys::default();
            let frontier = Frontier::at_cut(&candidate);
            let mut table = Vec::new();
            let mut reads = Vec::new();
            for _ in 0..len {
                let n = code % 4;
                code /= 4;
                let (id, fresh) = oracle.observe_bind(&n);
                if fresh {
                    table.push(n);
                }
                reads.push((n, id));
            }
            assert!(frontier.commit(&candidate, &table, 0, table.len()));
            for (key, id) in reads {
                assert_eq!(candidate.observe_bind(&key), (id, false));
            }
            assert_eq!(*candidate.borrow(), *oracle.borrow());
        }
    }
}
