use super::host::{Host, Kind, Ticket};

#[test]
fn reusing_a_slot_cannot_retarget_a_delayed_completion() {
    let mut host = Host::new(9);
    let old = host.submit(3).unwrap();
    assert!(host.submit(3).is_none());
    host.cancel(old);
    let new = host.submit(3).unwrap();
    assert_ne!(old, new);
    for stale in [old, Ticket { owner: 8, ..new }, Ticket { slot: 4, ..new }] {
        host.notify(stale);
        host.dispatch();
        assert_eq!(host.stage(new), "waiting");
        assert_eq!(host.log.borrow().released.last(), Some(&Kind::Reply(stale)));
    }
    host.notify(new);
    host.notify(new);
    host.dispatch();
    host.drain();
    assert!(!host.exited());
    host.finish(new, true);
    assert!(host.exited());
    host.notify(new);
    host.dispatch();
    host.abort();
    host.verify_exit();
    let log = host.log.borrow();
    assert_eq!(log.resumes, [new]);
    assert_eq!(log.writes, [new]);
    assert_eq!(
        log.released
            .iter()
            .filter(|k| **k == Kind::Reply(new))
            .count(),
        3
    );
}

#[test]
fn draining_accepts_completions_but_no_children() {
    let mut host = Host::new(1);
    let a = host.submit(0).unwrap();
    let b = host.submit(1).unwrap();
    let c = host.submit(2).unwrap();
    host.drain();
    assert!(host.submit(3).is_none());
    host.notify(b);
    host.notify(a);
    host.notify(c);
    host.cancel(a);
    host.dispatch();
    host.dispatch();
    host.finish(c, true);
    assert!(!host.exited());
    host.finish(b, false);
    host.verify_exit();
    let log = host.log.borrow();
    assert_eq!(log.resumes, [b, c]);
    assert_eq!(log.writes, [c]);
    assert_eq!(log.released.last(), Some(&Kind::Parent));
}

#[test]
fn failure_and_abort_do_not_commit_unfinished_writes() {
    for parent_first in [false, true] {
        let mut host = Host::new(1);
        let done = host.submit(0).unwrap();
        let failed = host.submit(1).unwrap();
        let active = host.submit(2).unwrap();
        let ready = host.submit(3).unwrap();
        let waiting = host.submit(4).unwrap();
        for key in [done, failed, active] {
            host.notify(key);
            host.dispatch();
        }
        host.finish(done, true);
        host.notify(ready);
        if parent_first {
            host.abort();
        }
        host.finish(failed, false);
        host.abort();
        host.notify(waiting);
        host.dispatch();
        assert_eq!(host.stage(ready), "closed");
        assert_eq!(host.stage(waiting), "closed");
        assert_eq!(host.stage(active), "stopping");
        assert!(!host.exited());
        host.checkpoint(active);
        host.finish(active, true);
        host.abort();
        host.verify_exit();
        let log = host.log.borrow();
        assert_eq!(log.resumes, [done, failed, active]);
        assert_eq!(log.writes, [done]);
        assert_eq!(log.released.last(), Some(&Kind::Parent));
    }
}

#[test]
fn empty_parent_exits_once() {
    let mut host = Host::new(7);
    host.drain();
    host.abort();
    assert!(host.submit(0).is_none());
    host.verify_exit();
    assert_eq!(host.log.borrow().released, [Kind::Parent]);
}
