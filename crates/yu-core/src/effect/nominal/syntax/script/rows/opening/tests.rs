use super::*;
use std::collections::BTreeMap;

#[test]
fn a_full_table_updates_existing_names_before_promoting() {
    let mut m = Names::<2>::default();
    assert!(m.is_empty());
    m.insert(Id::MAX, 1);
    m.insert(0, 2);
    m.insert(0, 3);
    assert_eq!(m.intern(Id::MAX, || panic!("second lookup allocated")), 1);
    assert!(matches!(&m, Names::Few(pairs) if pairs.is_full()));
    assert_eq!(m.intern(Id::MAX - 1, || 4), 4);
    assert!(matches!(m, Names::Many(_)));
    assert_eq!(m[&0], 3);
    assert_eq!(m[&Id::MAX], 1);
    m.insert(0, 19);
    assert_eq!(m.intern(0, || panic!("index lost an update")), 19);
}

fn use_slot<const N: usize>(m: &mut Names<N>, k: Id, v: Option<Id>, n: &mut Id) -> Id {
    if let Some(v) = v {
        m.insert(k, v);
    }
    m.intern(k, || {
        *n += 1;
        *n
    })
}

#[test]
fn arbitrary_openings_preserve_misses_and_all_namespaces() {
    use super::super::Instance;
    let keys = [0, Id::MAX, 1, 82, 2, 99, 3, 999, 4, 9, 1024, 4096, 3, 8];
    for salt in 0..64 {
        let mut reference = BTreeMap::new();
        let mut opened = Instance::default();
        let mut next = 0;
        let mut assigned = 0;
        for i in 0..512 {
            let k = keys[(i * 13 + salt * 5) % keys.len()];
            let kind = (i + salt) % 5;
            let value = (i ^ salt) % 7;
            let replace = (i + salt * 3) % 4 == 0;
            if replace {
                reference.insert((kind, k), value);
            }
            let expected = *reference.entry((kind, k)).or_insert_with(|| {
                next += 1;
                next
            });
            let new = replace.then_some(value);
            let result = match kind {
                0 => use_slot(&mut opened.values, k, new, &mut assigned),
                1 => use_slot(&mut opened.tails, k, new, &mut assigned),
                2 => use_slot(&mut opened.lists, k, new, &mut assigned),
                3 => use_slot(&mut opened.indexed, k, new, &mut assigned),
                _ => use_slot(&mut opened.records, k, new, &mut assigned),
            };
            assert_eq!((result, assigned), (expected, next));
        }
        let actual: BTreeMap<_, _> = [
            opened.values.iter().collect::<Vec<_>>(),
            opened.tails.iter().collect(),
            opened.lists.iter().collect(),
            opened.indexed.iter().collect(),
            opened.records.iter().collect(),
        ]
        .into_iter()
        .enumerate()
        .flat_map(|(i, entries)| entries.into_iter().map(move |(&k, &v)| ((i, k), v)))
        .collect();
        assert_eq!(actual, reference);
    }
}
