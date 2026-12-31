use super::*;

const LOOP: &str = r#"my run () =
    my $xs = (0..<6889).map \_ -> (0-1)
    &xs[0] = 0
    my saved = $xs
    for i in 0..<6889:
        if i == 16: last
        &xs[i] = $xs[i]+i+1
    ($xs[15],saved[15])
say: run()"#;

#[test]
fn local_plan_survives_vm_drop_but_snapshot_and_cursor_do_not() {
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(LOOP.into(), None)
        .unwrap();
    let cache = &p.0.ranges;
    let answer = b"(15, -1)\n";
    assert_eq!(p.observe(65536).unwrap().0, answer);
    assert!(cache.sites.lock().unwrap().is_empty());
    let run = || {
        let (out, report) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(out, answer);
        assert_eq!(report.local_steps, 16);
    };
    run();
    let entry = || {
        let sites = cache.sites.lock().unwrap();
        let [(_, Choice::Local(plan))] = sites.as_slice() else {
            panic!("missing local plan")
        };
        Arc::clone(plan)
    };
    let plan = entry();
    run();
    assert!(Arc::ptr_eq(&entry(), &plan));
    // A busy or borrowed cache must be equivalent to a cold one.
    let guard = cache.sites.lock().unwrap();
    run();
    drop(guard);
    assert!(Arc::ptr_eq(&entry(), &plan));
    assert_eq!(p.observe(65536).unwrap().0, answer);
    for depth in [0, 1, 2, 8] {
        assert_eq!(p.run(depth), p.observe(depth).map(|r| r.0));
    }
}

#[test]
fn a_whole_hint_still_binds_the_handler_and_releases_no_state_on_a_miss() {
    let src = r#"act ask:
    our get: () -> int
my run n =
    my $s = 0
    for i in 0..<n: &s += ask::get () + i
    $s
my fixed (x:[ask] _) = catch x:
    ask::get (), k -> fixed (k 10)
    y -> y
say: fixed (run 128)
say: fixed (run 3)"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let out = p.observe(65536).unwrap().0;
    assert_eq!(out, b"9408\n33\n");
    for builds in [1, 0] {
        let (actual, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(actual, out);
        assert_eq!(
            (r.ssa_plan_builds, r.ssa_steps, r.ssa_requests),
            (builds, 128, 128)
        );
        assert!(matches!(
            p.0.ranges.sites.lock().unwrap().as_slice(),
            [(_, Choice::Whole)]
        ));
    }
}

#[test]
fn descriptions_remain_bounded_and_distinct_by_step() {
    let entries = RangeCache::default();
    for i in 0..CAPACITY * 3 {
        entries.remember(i, Choice::Whole);
        entries.remember(i, Choice::Whole);
    }
    assert_eq!(entries.sites.lock().unwrap().len(), CAPACITY);
    assert!(entries.get(0).is_none());
    assert!(entries.get(CAPACITY * 3 - 1).is_some());
}

#[test]
fn a_value_request_can_enter_ssa_without_a_discarded_local_plan() {
    let src = r"act out:
    our give: int -> int
my sum n =
    my $s = 0
    for i in 0..<n:
        if i < 64: &s += out::give i
        else: &s += i
    $s
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+1), s+v)
    ans -> ans+s
say: total(sum 128, 0)";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut report = Report::default();
    let mut used_local = false;
    let out = execute_with::<false>(&p.0, 65536, &mut report, None, false, |m| {
        used_local |= !m.local_loops.sites.is_empty();
        true
    })
    .unwrap();
    assert_eq!(out, b"10208\n");
    assert_eq!(out, p.observe(65536).unwrap().0);
    assert_eq!((report.ssa_steps, report.ssa_requests), (128, 64));
    assert!(!used_local);
    for depth in [0, 1, 2, 8] {
        assert_eq!(p.run(depth), p.observe(depth).map(|r| r.0));
    }
}
