mod prefix;
use prefix::*;

type Map = Keys<&'static str>;
type List = Origins<u32>;

fn snapshot(keys: &Map, origins: &List) -> Option<Tables<&'static str, u32>> {
    let mut c = Cursor::default();
    c.advance(keys, origins, End::now(keys, origins));
    c.seal(keys, origins)
}

#[test]
fn repeat_reads_nested_origins_and_late_insertions() {
    let (keys, mut origins, mut record) = (Map::default(), List::default(), Cursor::default());
    assert_eq!(keys.bind(&"x"), u64::MAX);
    origins.push(2);
    let first = End::now(&keys, &origins);
    assert_eq!(record.advance(&keys, &origins, first), End::default());
    assert_eq!(keys.bind(&"x"), u64::MAX);
    assert_eq!(keys.bind(&"y"), u64::MAX - 1);
    origins.push(2);
    let second = End::now(&keys, &origins);
    assert_eq!(record.advance(&keys, &origins, second), first);
    keys.bind(&"late");
    origins.push(9);
    let saved = record.seal(&keys, &origins).unwrap();
    assert_eq!(saved.keys, ["x", "y"]);
    assert_eq!(saved.origins, [2, 2]);
    assert_eq!(
        saved.compare(first, second, &keys, &origins),
        [false, false]
    );

    let (mut other, mut seen, mut replay) = (Map::default(), List::default(), Cursor::default());
    other.bind(&"x");
    seen.push(2);
    assert_eq!(
        saved.compare(replay.advance(&other, &seen, first), first, &other, &seen),
        [true, true]
    );
    other.merge(&Map::default());
    seen.push(2);
    other.bind(&"y");
    assert_eq!(replay.advance(&other, &seen, second), first);
    assert_eq!(saved.compare(first, second, &other, &seen), [true, true]);
}

#[test]
fn bulk_overwrite_invalidates_equal_length_and_suffix() {
    let (mut live, origins, mut replay) = (Map::default(), List::default(), Cursor::default());
    live.bind(&"a");
    live.bind(&"b");
    let expected = snapshot(&live, &origins).unwrap();
    let end = End::now(&live, &origins);
    replay.advance(&live, &origins, end);
    let reversed = Map::default();
    reversed.bind(&"b");
    reversed.bind(&"a");
    live.merge(&reversed);
    assert_eq!(End::now(&live, &origins), end);
    let from = replay.advance(&live, &origins, end);
    assert_eq!(from, End::default());
    assert_eq!(expected.compare(from, end, &live, &origins), [false, true]);
    assert!(replay.seal(&live, &origins).is_none());
}

#[test]
fn recheck_even_when_replaced_tables_are_the_same_size() {
    let (live, mut origins, mut c) = (Map::default(), List::default(), Cursor::default());
    live.bind(&"k");
    origins.push(8);
    let old = snapshot(&live, &origins).unwrap();
    let end = End::now(&live, &origins);
    c.advance(&live, &origins, end);
    let copy = live.clone();
    assert_eq!(c.advance(&copy, &origins, end), End::default());
    assert_eq!(
        old.compare(End::default(), end, &copy, &origins),
        [true, true]
    );
    let mut changed = List::default();
    changed.push(7);
    let from = c.advance(&copy, &changed, end);
    assert_eq!(from, End::default());
    assert_eq!(old.compare(from, end, &copy, &changed), [true, false]);
}

#[test]
fn invalid_or_missing_indices_never_form_a_record() {
    let mut keys = Map::default();
    let origins = List::default();
    keys.bind(&"x");
    keys.get_mut().insert("y", u64::MAX);
    assert!(snapshot(&keys, &origins).is_none());
    keys.get_mut().insert("y", u64::MAX - 2);
    assert!(snapshot(&keys, &origins).is_none());
}

#[test]
fn compare_each_prefix_until_first_mismatch() {
    // Exhaust all pairs of length-four streams of binding events, including
    // repeat reads. Each event can also append a new origin.
    for l in 0..256 {
        let keys = Map::default();
        let mut origins = List::default();
        let mut old = Vec::new();
        for i in 0..4 {
            keys.bind(&["a", "b"][(l >> (2 * i)) & 1]);
            if l & (2 << (2 * i)) != 0 {
                origins.push(i);
            }
            old.push(snapshot(&keys, &origins).unwrap());
        }
        let saved = old.last().unwrap();
        for r in 0..256 {
            let (mut keys, mut origins, mut c) =
                (Map::default(), List::default(), Cursor::default());
            for (i, prior) in old.iter().enumerate() {
                keys.bind(&["a", "b"][(r >> (2 * i)) & 1]);
                if r & (2 << (2 * i)) != 0 {
                    origins.push(i as u32);
                }
                let from = c.advance(&keys, &origins, End::now(&keys, &origins));
                let end = End {
                    keys: prior.keys.len(),
                    origins: prior.origins.len(),
                };
                let actual = saved.compare(from, end, &keys, &origins);
                let mut all = keys
                    .borrow()
                    .iter()
                    .map(|(n, i)| (u64::MAX - i, *n))
                    .collect::<Vec<_>>();
                all.sort_unstable();
                assert_eq!(
                    actual,
                    [
                        all.iter().map(|(_, n)| *n).eq(prior.keys.iter().copied()),
                        *origins == prior.origins[..]
                    ]
                );
                if actual != [true, true] {
                    break;
                }
                keys.merge(&Map::default());
            }
        }
    }
}
