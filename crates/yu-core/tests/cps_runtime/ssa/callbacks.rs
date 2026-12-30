//! Entry, reentry and bailout from applications and recursive returns.
use super::*;

const CALLBACK: &str = r"act out:
    our give: int -> int
my sum f n = (0..<n).fold 3 \s i -> s+f i
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(sum (\i -> out::give (i*3)) 131, 2)";

const RIGHT: &str = r"my walk f xs i n =
    if i < n: f xs[i] (walk f xs (i+1) n)
    else: 7
my xs=(0..<131).map \i -> i+1
say: walk (\x y -> std::int::mod (x*7+y*13) 10007) xs 0 131";

const NUM: &str = r"my walk n = if n == 0: 1 else: n - walk (n-1)
say: walk 131";

const REC: &str = r"act out:
    our give: int -> int
my run f i n s = if i < n: run f (i+1) n (s+f i) else: s
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(run (\i -> out::give (i*3)) 0 131 3, 2)";

const REVERSE: &str = r"my walk xs n =
    if n == 0: 3
    else: std::int::mod ((walk xs (n-1))*31+xs[n-1]) 10007
my xs=(0..<131).map \i -> i*7+1
say: walk xs 131";

const DOTS: &str = r"my walk xs n =
    if n == 0: 0.25
    else: walk xs (n-1) + xs[n-1]
my xs=(0..<131).map \i -> 1.0*i-0.25
say: walk xs 131";

#[test]
fn a_send_keeps_its_reply_and_the_next_handler_state() {
    for (src, answer, requests) in [
        (CALLBACK, "34458\n", 131),
        (REC, "34458\n", 131),
        (
            r"act out:
    our give: int -> int
my sum f n =
    my $s=3
    for i in 0..<n: &s+=f i
    $s
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(sum (\i -> out::give (i*3)) 131, 2)",
            "34458\n",
            131,
        ),
        (
            r"act out:
    our give: int -> int
my sum f n = (0..<n).fold 3 f
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(sum (\s i -> s+out::give (i*3)) 131, 2)",
            "34458\n",
            131,
        ),
        (
            r"act out:
    our give: int -> int
my sum f n = (0..<n).fold 3 \s i -> s+f i
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(sum (\i -> if i < 32: i else: out::give (i*3)) 131, 2)",
            "29706\n",
            99,
        ),
        (
            r"act out:
    our give: int -> int
my sum f n = (0..<n).fold 3 \s i -> s+f i
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(sum (\i -> out::give (i*3) + out::give (i*2)) 131, 2)",
            "77557\n",
            262,
        ),
        (
            r"my add scale s i = s+scale*i
my sum f n = (0..<n).fold 3 f
say: sum (add 3) 131",
            "25548\n",
            0,
        ),
    ] {
        let r = trial(src, answer);
        assert_eq!(
            (r.ssa_steps, r.ssa_requests, r.ssa_rollbacks),
            (131, requests, 0),
            "{src}"
        );
    }
}

#[test]
fn cut_drops_the_pending_callback_and_overflow_replays_once() {
    let r = trial(
        r"act out:
    our give: int -> int
my sum f n = (0..<n).fold 3 \s i -> s+f i
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> if v > 190: v+s else: total(k (v+s), s+1)
    ans -> ans+s
say: total(sum (\i -> out::give (i*3)) 131, 2)",
        "258\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_requests, r.ssa_stops), (65, 65, 1));
    let src = CALLBACK.replace("fold 3", "fold 9223372036854745800");
    let r = trial(&src, "9223372036854780255\n");
    assert_eq!((r.ssa_steps, r.ssa_requests, r.ssa_rollbacks), (0, 0, 1));
}

#[test]
fn unwind_in_return_order_and_rebind_the_base_case() {
    for (src, answer) in [
        (RIGHT, "2760\n"),
        (
            r"my walk f xs i n =
    if i < n:
        my v = walk f xs (i+1) n
        f xs[i] v
    else: 7
my xs=(0..<131).map \i -> i+1
say: walk (\x y -> std::int::mod (x*7+y*13) 10007) xs 0 131",
            "2760\n",
        ),
        (NUM, "65\n"),
        (REVERSE, "1039\n"),
        (DOTS, "8482.5\n"),
    ] {
        let r = trial(src, answer);
        assert_eq!((r.ssa_steps, r.ssa_rollbacks), (131, 0), "{src}");
    }
    let r = trial(
        r"my walk xs a n =
    if n == 0: a
    else: xs[n-1] - walk xs a (n-1)
my xs=(0..<131).map \i -> i+1
say: walk xs 42 131
say: walk xs 17 130",
        "24\n82\n",
    );
    assert_eq!(
        (r.ssa_steps, r.ssa_plan_builds, r.ssa_plan_hits),
        (261, 1, 1)
    );
}

#[test]
fn compare_depth_before_and_after_a_cache_hit() {
    for src in [RIGHT, NUM, REVERSE, REC, CALLBACK] {
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.into(), None)
            .unwrap();
        for depth in [65536, 0, 1, 2, 3, 4, 5, 8, 129, 130, 131, 132, 133, 134] {
            assert_eq!(
                p.evaluate_ssa(depth).map(|v| v.0),
                p.observe(depth).map(|v| v.0),
                "{src} at {depth}"
            );
        }
    }
}

#[test]
fn never_reverse_a_request_on_descent_or_a_changing_argument() {
    let src = r"act out:
    our give: int -> int
my walk n =
    if n == 0: 3
    else: out::give n + walk (n-1)
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v*s), s+1)
    ans -> ans+s
say: total(walk 131, 2)";
    let r = trial(
        src,
        &format!("{}\n", 136 + (1..=131).map(|n| n * (133 - n)).sum::<i32>()),
    );
    assert_eq!(r.ssa_steps, 0);
    let r = trial(
        r"my walk n s = if n == 0: s else: 1+walk (n-1) (s+n)
say: walk 131 2",
        "8779\n",
    );
    assert_eq!(r.ssa_steps, 0);
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_callbacks_keep_the_cut_and_order_of_returns() {
    for (src, steps, requests, stops) in [
        (CALLBACK.replace("131", "32771"), 32771, 32771, 0),
        (
            r"act out:
    our give: int -> int
my sum f n = (0..<n).fold 3 \s i -> s+f i
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> if v > 190: v+s else: total(k (v+s), s+1)
    ans -> ans+s
say: total(sum (\i -> out::give (i*3)) 131, 2)"
                .replace("131", "32771")
                .replace("190", "75000"),
            25002,
            25002,
            1,
        ),
        (REVERSE.replace("131", "32771"), 32771, 0, 0),
    ] {
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.into(), None)
            .unwrap();
        let out = p.observe(65536).unwrap().0;
        for _ in 0..2 {
            let (v, r) = p.evaluate_ssa(65536).unwrap();
            assert_eq!(v, out);
            assert_eq!(
                (r.ssa_steps, r.ssa_requests, r.ssa_stops),
                (steps, requests, stops)
            );
            // A cold plan with a cut probes the first 2048 iterations before compiling.
            let prefix = if stops != 0 && r.ssa_native_builds != 0 {
                2048
            } else {
                0
            };
            assert_eq!(r.ssa_native_steps, steps - prefix);
        }
    }
}

#[test]
fn each_batch_preserves_the_next_request_and_rebinds_the_owner() {
    let r = trial(
        r"act out:
    our give: int -> int
my sum f n =
    my v = (0..<n).fold 3 \s i -> s+f i
    my u = (0..<n).fold 4 \s i -> s+f i
    v + u + out::give 8
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
say: total(sum (\i -> out::give (i*3)) 131, 2)
say: total(sum (\i -> out::give (i*3)) 131, 12)",
        "86349\n88989\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_requests), (524, 524));
    let r = trial(
        r"act out:
    our give: int -> int
my sum f n = (0..<n).fold 3 \s i -> s+f i
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    ans -> ans+s
my go a k = total(sum (\i -> if i < k: i else: out::give (i*3)) 131, a)
say: go 2 131
say: go 2 0
say: go 12 131",
        "8520\n34458\n8530\n",
    );
    assert_eq!(
        (r.ssa_steps, r.ssa_requests, r.ssa_plan_hits),
        (393, 131, 2)
    );
}
