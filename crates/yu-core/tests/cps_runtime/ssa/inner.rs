//! Tail calls inside a fold or handler share the outer transaction.
use super::*;

const GIVE: &str = r"act out:
    our give: int -> int
my inner(n, x) =
    if n == 0: x
    else: inner(n-1, x + out::give n)
my run m = (0..<m).fold 0 \s i -> s + inner(std::int::mod i 5, i)
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(run 131, 2)";

#[test]
fn each_inner_step_sees_the_previous_reply_and_handler_state() {
    let mut state = 2;
    let mut sum = 0;
    for i in 0..131 {
        sum += i;
        for n in (1..=i % 5).rev() {
            sum += n + state;
            state += 1;
        }
    }
    let r = trial(GIVE, &format!("{}\n", sum + state));
    assert_eq!(
        (r.ssa_steps, r.ssa_requests, r.ssa_rollbacks),
        (131, 260, 0)
    );
}

#[test]
fn the_accumulator_can_supply_a_recursive_argument() {
    let src = r"my gcd(a,b) = if b == 0: a else: gcd(b, std::int::mod a b)
my run n = (1..n).fold 1 \s i -> s+gcd(s,i)
say: run 131";
    // The first two updates yield 2 and 4. From i=3 the arguments
    // are consecutive integers, so each update adds exactly one.
    let r = trial(src, "133\n");
    assert_eq!(r.ssa_steps, 131);
}

#[test]
fn swaps_use_the_previous_tuple_and_rebind_the_callback() {
    let src = r"my go(n, a, b) = if n > 0: go(n-1, b, a+b) else: a
my run f c = (0..<131).fold 7 \s i -> f(3,i,c)-s
say: run go 4
say: run go 75";
    let sum = |c: i64| (0..131).fold(7, |s, i| i + 2 * c - s);
    let r = trial(src, &format!("{}\n{}\n", sum(4), sum(75)));
    assert_eq!((r.ssa_steps, r.ssa_plan_hits), (262, 1));
}

#[test]
fn consecutive_inner_calls_thread_the_surrounding_sends() {
    let src = GIVE.replace(
        "s + inner(std::int::mod i 5, i)",
        "s + out::give i + inner(2,i) + inner(1,i) + out::give 0",
    );
    let sum = (0..131)
        .map(|i| {
            let old = 2 + 5 * i;
            3 * i + 4 + 5 * old + 10
        })
        .sum::<i64>()
        + 2
        + 5 * 131;
    let r = trial(&src, &format!("{sum}\n"));
    assert_eq!((r.ssa_steps, r.ssa_requests), (131, 655));
}

#[test]
fn the_exit_test_counts_against_the_limit_and_failure_replays_once() {
    let lib = Prelude::standard().unwrap();
    for (n, expected_steps) in [(1023, 131), (1024, 0)] {
        let src = GIVE.replace("std::int::mod i 5", &format!("(if i == 130: {n} else: 1)"));
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        let expected = p.observe(65536).unwrap().0;
        let (answer, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(answer, expected);
        assert_eq!(
            (r.ssa_steps, r.ssa_rollbacks),
            (expected_steps, usize::from(n == 1024))
        );
        assert_eq!(r.ssa_requests, if n == 1023 { 1153 } else { 0 });
    }
}

#[test]
fn overflowing_after_many_replies_preserves_the_original_seed() {
    let src = GIVE.replace("fold 0", "fold 9223372036854745800");
    let expected = 9223372036854745800i128
        + (0..131).sum::<i128>()
        + 26 * (1 + 3 + 6 + 10)
        + (2..262).sum::<i128>()
        + 262;
    let r = trial(&src, &format!("{expected}\n"));
    assert_eq!((r.ssa_steps, r.ssa_requests, r.ssa_rollbacks), (0, 0, 1));
}

#[test]
fn a_cut_in_the_inner_loop_discards_pending_results() {
    let src = GIVE
        .replace(
            "total(k (v+s), s+1)",
            "if s == 6003: v+s else: total(k (v+s), s+1)",
        )
        .replace("run 131", "run 32770");
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    // After 600 full groups and the next single request, n=2 causes the cut.
    assert_eq!(p.observe(65536).unwrap().0, b"6005\n");
    for _ in 0..2 {
        let (answer, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(answer, b"6005\n");
        assert_eq!((r.ssa_steps, r.ssa_requests, r.ssa_stops), (3003, 6002, 1));
        #[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
        assert!(r.ssa_native_steps > 0);
    }
}

#[test]
fn nested_folds_keep_the_same_depth_before_and_after_promotion() {
    let src = r"my gcd(a,b) = if b == 0: a else: gcd(b,std::int::mod a b)
my f n = (1..n).fold 0 \s i -> (1..n).fold s \t j -> t+gcd(i,j)
say: f 120";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for run in 0..4 {
        let (result, report) = p.evaluate_ssa(65536).unwrap();
        if run < 2 {
            // The direct integer decoder runs until the traversal is hot.
            assert_eq!((report.ssa_steps, report.ssa_native_steps), (0, 0));
        }
        assert_eq!(result, b"46432\n");
    }
    for d in 0..8 {
        assert_eq!(p.run(d), p.observe(d).map(|r| r.0));
    }
    #[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
    assert_eq!(p.evaluate_ssa(65536).unwrap().1.ssa_native_steps, 14400);
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_exhaustion_discards_the_handler_state_and_reuses_the_code() {
    let src = GIVE
        .replace("0..<m", "0..<32770")
        .replace(
            "std::int::mod i 5",
            "(if i == 32769: m else: if i < 3: 1 else: 0)",
        )
        .replace(
            "say: total(run 131, 2)",
            r"say: total(run 1023, 2)
say: total(run 1024, 2)
say: total(run 2, 2)",
        );
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let sum = |m: i64| {
        // Payloads 1,1,1 followed by m down to 1. Each reply also
        // contains the previous handler state, initially two.
        let last = 5 + m;
        (0..32770).sum::<i64>() + 3 + m * (m + 1) / 2 + (2..last).sum::<i64>() + last
    };
    let expected = format!("{}\n{}\n{}\n", sum(1023), sum(1024), sum(2));
    let (out, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(out, expected.as_bytes());
    assert_eq!(p.observe(65536).unwrap().0, out);
    assert_eq!(
        (r.ssa_native_steps, r.ssa_rollbacks, r.ssa_requests),
        (65540, 1, 1031)
    );
    assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (1, 2));
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn a_promoted_range_fold_does_not_replay_a_failed_native_attempt_twice() {
    let total = (0..32768i128).map(|i| i + 7).sum::<i128>();
    let too_large = i128::from(i64::MAX) + 1;
    let seed = too_large - total;
    let src = format!(
        r"my go(n,x,c) = if n == 0: x else: go(n-1,x+c,c)
my run k = (0..<32768).fold k \s i -> s+go(1,i,7)
say: run 0
say: run {seed}
say: run 5"
    );
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(
        out,
        format!("{total}\n{too_large}\n{}\n", total + 5).as_bytes()
    );
    assert_eq!((r.ssa_native_steps, r.ssa_rollbacks), (65536, 1));
    assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (1, 2));
}
