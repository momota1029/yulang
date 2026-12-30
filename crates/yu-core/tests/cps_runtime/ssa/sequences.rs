//! Check transitions between different closure environments and list owners.
use super::*;

#[test]
fn indexed_folds_and_iteration() {
    for (src, answer) in [
        (
            r"my xs:array int=[7,33,11,26,5,18,1,8]
my next (xs:array int) n =
    (0..<n).fold 3 \s i -> xs[std::int::mod (s+i) 8]
say: next xs 131",
            "33\n",
        ),
        (
            r"my next xs n =
    (0..<n).fold 3 \s i -> xs[std::int::mod (s+i) 64]
my xs = (0..<64).map \i -> i*17+3
say: next xs 131",
            "751\n",
        ),
        (
            r"my xs = (0..<64).map \i -> i*17+3
my ys = (0..<131).map \i -> i*3
my sum xs ys =
    ys.fold 3 \s i -> xs[std::int::mod (s+i) 64]
say: sum xs ys",
            "309\n",
        ),
        (
            r"my xs = (0..<64).map \i -> i*17+3
my ys = (0..<131).map \i -> i*3
my sum xs ys =
    my $s=3
    for i in ys: &s=xs[std::int::mod ($s+i) 64]
    $s
say: sum xs ys",
            "309\n",
        ),
        (
            r"my total xs n =
    (0..<n).fold 0 \s i -> s+(0..<10).fold 0 (\t j -> t+xs[std::int::mod (i*j+t) 64])
my xs=(0..<64).map \i -> i*3
say: total xs 131",
            "110241\n",
        ),
        (
            r"my next xs n = (0..<n).fold 3 \s i -> xs[std::int::mod (s+i) 64]
say: next [..(11..<75)] 131",
            "39\n",
        ),
        (
            r"my xs=(0..<64).map \i -> i<23
my total xs n = (0..<n).fold 0 \s i -> if xs[std::int::mod (s+i) 64]: s+1 else: s+2
say: total xs 131",
            "201\n",
        ),
    ] {
        let r = trial(src, answer);
        assert_eq!((r.ssa_steps, r.ssa_rollbacks), (131, 0), "{src}");
    }
}

#[test]
fn strict_helpers_and_partial_applications() {
    for (src, answer) in [
        (
            r"my xs = (0..<64).map \i -> i*17+3
my ys = (0..<131).map \i -> i*3
my sum f xs ys =
    ys.fold 3 \s i -> f xs[std::int::mod (s+i) 64]
my run k = sum (\x -> if x < k: x+1 else: x-k) xs ys
say: run 51",
            "972\n",
        ),
        (
            r"my xs = (0..<64).map \i -> i*17+3
my ys = (0..<131).map \i -> i*3
my add k x = if x < k: x+1 else: x-k
my sum f xs ys =
    ys.fold 3 \s i -> f xs[std::int::mod (s+i) 64]
say: sum (add 51) xs ys",
            "972\n",
        ),
        (
            r"my h a b = a*3+b
my total f xs n =
    (0..<n).fold 0 \s i -> s+f i xs[std::int::mod i 64]
my xs=(0..<64).map \i -> i*3
say: total h xs 131",
            "37650\n",
        ),
        (
            r"my xs = (0..<64).map \i -> 1.0*i+0.25
my sum f xs n = (0..<n).fold 0.0 \s i -> s+f xs[std::int::mod (i*7) 64]
say: sum (\x -> x*2.0) xs 131",
            "8171.5\n",
        ),
    ] {
        let r = trial(src, answer);
        assert_eq!((r.ssa_steps, r.ssa_rollbacks), (131, 0), "{src}");
    }
}

#[test]
fn simultaneous_tail_arguments_and_bounds() {
    for (src, answer) in [
        (
            r"my walk xs n a b =
    if n == 0: b
    else: walk xs (n-1) b (a+xs[std::int::mod (b+n) 64])
my xs = (0..<64).map \i -> i*17+3
say: walk xs 131 0 7",
            "32124\n",
        ),
        (
            r"my walk xs i s =
    if i < builtin::length xs: walk xs (i+1) (s+xs[i])
    else: s
my xs = (0..<131).map \i -> i*3
say: walk xs 0 17",
            "25562\n",
        ),
        (
            r"my loop xs n s =
    if n == 0: s
    else: loop xs (n-1) (s+xs[std::int::mod (n*7) 64])
my xs = (0..<64).map \i -> i*3
say: loop xs 131 0",
            "12222\n",
        ),
        (
            r"my loop f i n s =
    if i < n: loop f (i+1) n (s+f i)
    else: s
my go k = loop (\i -> if i < k: i*7 else: i-k) 0 131 0
say: go 41",
            "9745\n",
        ),
    ] {
        let r = trial(src, answer);
        assert_eq!((r.ssa_steps, r.ssa_rollbacks), (131, 0), "{src}");
    }
}

#[test]
fn recheck_closure_code_captures_and_depth_on_reentry() {
    let src = r"my sum f xs n =
    (0..<n).fold 0 \s i -> s+f xs[std::int::mod i 64]
my go k =
    my xs=(0..<64).map \i -> i+k
    sum (\x -> x+k) xs 128
say: go 7
say: go 31
say: sum (\x -> x*2) (0..<64).map(\i -> i+1) 128";
    let r = trial(src, "5824\n11968\n8320\n");
    assert_eq!(
        (r.ssa_plan_builds, r.ssa_plan_hits, r.ssa_steps),
        (2, 1, 384)
    );
    for src in [
        src,
        r"my loop f i n s =
    if i < n: loop f (i+1) n (s+f i)
    else: s
my go k = loop (\i -> if i < k: i*7 else: i-k) 0 131 0
say: go 41",
        r"my h a b = a*3+b
my total f xs n =
    (0..<n).fold 0 \s i -> s+f i xs[std::int::mod i 64]
my xs=(0..<64).map \i -> i*3
say: total h xs 131",
        r"my total xs n =
    (0..<n).fold 0 \s i -> s+(0..<10).fold 0 (\t j -> t+xs[std::int::mod (i*j+t) 64])
my xs=(0..<64).map \i -> i*3
say: total xs 131",
    ] {
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.into(), None)
            .unwrap();
        for depth in [65536, 0, 1, 2, 3, 4, 5, 8, 129, 130, 131, 132, 133] {
            assert_eq!(
                p.evaluate_ssa(depth).map(|v| v.0),
                p.observe(depth).map(|v| v.0),
                "{src} at {depth}"
            );
        }
    }
}

#[test]
fn sends_stay_visible_in_the_body_and_in_the_callback() {
    let r = trial(
        r"act out:
    our give: int -> int
my times x = x*5
my numbers xs n =
    my $s = 0
    for i in 0..<n:
        my x = times xs[std::int::mod i 64]
        my delta = out::give x
        &s += delta
    $s
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 500: total(k (s+1), s+v) else: total(k (s-3), s-v)
    ans -> ans+s
my xs=(0..<64).map \i -> i*3
say: total(numbers xs 131, 1)",
        "-846517\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_requests), (131, 131));
    let r = trial(
        r"act log:
    our emit: int -> int
my total f xs n = (0..<n).fold 0 \s i -> s+f xs[std::int::mod i 64]
my run(x:[log] _, a:int) = catch x:
    log::emit v, k -> run(k (v+1), a+1)
    ans -> (a, ans)
my xs=(0..<64).map \i -> i+1
say: run(total (\x -> log::emit x) xs 131, 0)",
        "(131, 4297)\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_requests), (131, 131));
}

#[test]
fn refuse_a_drifting_bound_or_a_different_stride() {
    let r = trial(
        r"my walk xs i n s =
    if i < n: walk xs (i+1) (n-1) (s+xs[0])
    else: s
say: walk [2] 0 128 0",
        "128\n",
    );
    assert_eq!(r.ssa_steps, 0);
    let r = trial(
        r"my walk xs i n s =
    if i < n: walk xs (i+2) n (s+xs[0])
    else: s
say: walk [3] 0 128 0",
        "192\n",
    );
    assert_eq!(r.ssa_steps, 0);
}

#[test]
fn failed_tail_execution_restarts_with_the_original_arguments() {
    let r = trial(
        r"my walk xs n s =
    if n == 0: s
    else: walk xs (n-1) (s+xs[0])
say: walk [1] 128 9223372036854775806",
        "9223372036854775934\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (0, 1));
}

#[test]
fn rebind_both_ends_of_a_sliced_column() {
    let src = r"my next xs n = (0..<n).fold 3 \s i -> xs[std::int::mod (s+i) 64]
my run k =
    my xs=(0..<66).map \i -> i*17+k
    case xs: [_,..middle,_] -> next middle 32771, _ -> 0
say: run 8
say: run 15";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    assert_eq!(p.observe(65536).unwrap().0, b"977\n950\n");
    for _ in 0..2 {
        let (out, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(out, b"977\n950\n");
        assert_eq!((r.ssa_steps, r.ssa_rollbacks), (65542, 0));
        #[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
        assert_eq!(r.ssa_native_steps, 65542);
    }
}

#[test]
fn invalid_reads_after_a_change_of_storage_do_not_expose_hidden_elements() {
    for index in ["63", "-1", "64"] {
        let src = format!(
            r"my run xs n last =
    (0..<n).fold 0 \s i -> s+xs[if i < 32770: std::int::mod i 64 else: last]
my xs=(0..<66).map \i -> i*3
say: run [..(0..<64)] 32771 0
say: run xs 32771 64
say: case xs: [_,..middle,_] -> run middle 32771 ({index}), _ -> 0"
        );
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.into(), None)
            .unwrap();
        let expected = p.observe(65536).map(|v| v.0);
        if index == "63" {
            // A valid last index exercises the same operation on all three
            // layouts. The next runs differ only at the final read.
            let (out, r) = p.evaluate_ssa(65536).unwrap();
            assert_eq!(Ok(out), expected);
            assert_eq!((r.ssa_steps, r.ssa_plan_hits), (98313, 2));
            #[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
            assert_eq!(r.ssa_native_steps, 98313);
            continue;
        }
        assert!(expected.is_err(), "{index}: {expected:?}");
        for _ in 0..2 {
            assert_eq!(p.evaluate_ssa(65536).map(|v| v.0), expected);
        }
    }
}
