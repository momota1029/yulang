//! Force compilation after one successful, cold traversal. Counter
//! checks distinguish native execution from a correct portable retry.
use super::*;
mod projections;

fn compiled(src: &str) -> WalkNative {
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let reference = p.observe(65536).unwrap().0;
    let (cold, counts) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(reference, cold);
    assert_eq!(counts.walk_native.builds, 0);
    p.0.walks.warm();
    let (output, report) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(reference, output);
    assert!(report.walk_native.builds > 0, "{report:?}");
    let (again, reused) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(reference, again);
    assert_eq!(reused.walk_native.builds, 0);
    assert_eq!(reused.walk_native.calls, report.walk_native.calls);
    for depth in 0..=12 {
        assert_eq!(
            p.run(depth),
            p.observe(depth).map(|r| r.0),
            "{src} depth {depth}"
        );
    }
    report.walk_native
}

#[test]
fn requests_keep_parent_returns_and_old_seed() {
    let r = compiled(&format!(
        r#"{TREE}{REQUEST}my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(walk t 0 step, 5)"#
    ));
    assert_eq!((r.calls, r.misses, r.resumed), (1, 0, 3));
}

#[test]
fn branch_and_abort_keep_only_writes_before_the_cut() {
    for arm in [
        "out::give v, k -> if v == 7: v+s else: total(k v, s+1)",
        "out::give v, _ -> v+s",
    ] {
        let r = compiled(&format!(
            r#"{TREE}{REQUEST}my total(x: [out] _, s: int) = catch x:
    {arm}
    ans -> ans+s
my run t i =
    my $seen = i
    my read v = $seen+v
    my add z v =
        &seen = $seen*10+v
        my r = out::give v
        &seen = $seen + 100
        z+read r
    my a = total(walk t 0 add, i)
    a*10000+$seen
say: run t 1 + run t 2"#
        ));
        assert_eq!((r.calls, r.cuts, r.misses), (2, 2, 0));
    }
}

#[test]
fn arithmetic_miss_discards_the_entire_prefix() {
    let r = compiled(&format!(
        r#"{TREE}{REQUEST}my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
my run t factor =
    my $seen = 0
    my add z v =
        &seen = $seen*10+v
        z*factor + out::give v
    my a = total(walk t 1 add, 0)
    a*10000+$seen
say: run t 17
say: run t 2000000000
say: run t 13"#
    ));
    assert_eq!((r.calls, r.misses, r.resumed), (2, 1, 6));
}

#[test]
fn tail_reuses_one_window_and_a_full_stack_can_retry() {
    let r = compiled(&format!(
        r#"{TREE}my add z v = z+v
my lhs = (1..70).fold tree::leaf: \a v -> tree::node(a, v, tree::leaf)
my rhs = (1..70).fold tree::leaf: \a v -> tree::node(tree::leaf, v, a)
say: walk rhs 1 add
say: walk lhs 2 add
say: walk t 3 add"#
    ));
    assert_eq!((r.calls, r.misses), (2, 1));
}

#[test]
fn two_labels_and_shared_children() {
    let r = compiled(
        r#"enum binary = tip int | fork(binary, binary)
my total t f = case t:
    binary::tip v -> f v
    binary::fork(l, r) -> total l f + total r f
my score v = v*v
my a = binary::fork(binary::tip 3, binary::tip 5)
my b = binary::fork(a, a)
say: total(binary::fork(b, a), score)"#,
    );
    assert_eq!((r.calls, r.misses), (1, 0));
}

#[test]
fn real_steps_and_mixed_products() {
    let r = compiled(&format!(
        r#"{TREE}my run t x =
    my add z v = z+x*v
    walk t 0.5 add
say: run t 0.25 + run t 0.125"#
    ));
    assert_eq!((r.calls, r.misses), (2, 0));
}

#[test]
fn selected_widths_follow_the_current_float_capture() {
    let r = compiled(&format!(
        r#"{TREE}my run t i =
    my weight = 0.25+0.5*i
    my visit z v = z+weight*v
    my a = walk t 0.0 visit
    if a*4.0 == (1.0+2.0*i)*12: 1 else: 0
say: (0..<7).fold 0: \s i -> s + run t i"#
    ));
    assert_eq!((r.calls, r.misses), (7, 0));
}

#[test]
fn only_walks_that_fit_can_trigger_compilation() {
    let prelude = Prelude::standard().unwrap();
    for n in [31, 32, 127] {
        let src = format!(
            r#"{TREE}my add z v = z+v
my lhs = (1..{n}).fold tree::leaf: \a v -> tree::node(a, v, tree::leaf)
say: walk lhs 0 add"#
        );
        let p = prelude.compile_cps_program_at(src.into(), None).unwrap();
        let reference = format!("{}\n", n * (n + 1) / 2).into_bytes();
        let mut steps = 0;
        let mut builds = 0;
        let mut calls = 0;
        for _ in 0..512 {
            let (text, report) = p.evaluate_ssa(65536).unwrap();
            assert_eq!(text, reference);
            let r = report.walk_native;
            steps += r.interpreted;
            builds += r.builds;
            calls += r.calls;
            assert_eq!(r.misses, 0, "left branches: {n}");
            if calls > 0 {
                break;
            }
        }
        assert!(steps >= 1 << 16);
        let fits = usize::from(n == 31);
        assert_eq!((builds, calls), (fits, fits), "left branches: {n}");
    }
}

#[test]
fn float_cast_at_a_callback_preserves_replies_on_the_replayed_path() {
    let r = compiled(&format!(
        "{TREE}{REQUEST}{FLOAT_REPLY}say: run t\nsay: run t"
    ));
    assert_eq!((r.calls, r.misses, r.resumed), (2, 0, 6));
    assert!(r.replayed > 0);
}

#[test]
fn float_conversion_checks_both_signed_endpoints_and_retries_outside() {
    let r = compiled(&format!(
        r#"{TREE}my visit s (v: float) = s+v
my run x = walk (tree::node(tip 3, x, tip 2)) 0.5 visit
say: run 9007199254740992
say: run (0-9007199254740992)
say: run 9007199254740993
say: run (0-9007199254740993)
say: run 42"#
    ));
    assert_eq!((r.calls, r.misses), (3, 2));
}
