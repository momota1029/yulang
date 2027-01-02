mod log;
use log::Log;

#[test]
fn every_short_trace_with_holes_matches_a_vector() {
    for len in 0..=12 {
        for mask in 0..(1 << len) {
            let mut compact = Log::new();
            let mut original = Vec::new();
            for i in 0..len {
                let answer = (mask & (1 << i) != 0).then_some(17 * i);
                original.push(answer);
                compact.record(answer);
            }
            compact.seal();
            assert_eq!(compact.len(), original.len());
            assert_eq!(compact.items().len(), original.iter().flatten().count());
            let mut replay: Log<u32> = Log::new();
            let mut next = 0;
            for x in original {
                let answer = compact.lookup(replay.len(), next);
                assert_eq!(answer.copied(), x);
                next += usize::from(answer.is_some());
                replay.record(None);
            }
            assert_eq!(replay.len(), compact.len());
            assert_eq!(replay.capacity(), 0);
            assert!(compact.lookup(replay.len(), next).is_none());
            assert_eq!(compact.values_mut().count(), next);
        }
    }
}

#[test]
fn a_hole_does_not_consume_the_next_weak_owner() {
    use std::sync::Arc;
    let owner = Arc::new(37);
    let weak = Arc::downgrade(&owner);
    let mut log = Log::new();
    log.record(None);
    log.record(Some(owner));
    log.record(None);
    log.seal();
    assert!(log.lookup(0, 0).is_none());
    let kept = log.lookup(1, 0).unwrap();
    assert!(Arc::ptr_eq(kept, &weak.upgrade().unwrap()));
    assert!(log.lookup(2, 1).is_none());
    drop(log);
    assert!(weak.upgrade().is_none());
}
