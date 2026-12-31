//! Integer pair producers feed arbitrary callback arguments and returns.
use super::*;

const ROWS: &str = r"my xs = (0..<131).map: \i -> (i,i+1)
";

#[test]
fn a_pair_survives_branch_joins_and_simultaneous_accumulator_replacement() {
    let mut expected = (1, 2);
    for i in 0..131 {
        let (x, y) = if i < 53 { (i, i + 1) } else { (i + 1, i) };
        expected = (expected.1 + x, expected.0 + y);
    }
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my flip (x,y) = if x < 53: (x,y) else: (y,x)
my step (a,b) (k,v) = (b+k, a+v)
my ys = xs.map flip
say: ys.fold (1,2) step"
        ),
        &format!("{expected:?}\n"),
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (262, 0));
}

#[test]
fn separate_consumers_see_the_original_pairs() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my weighted scale =
    xs.fold 0: \s (x,y) -> s+scale*x+y
my dot s (x,y) = s+x*y
say: (weighted 3, weighted 7, xs.fold 0 dot)"
        ),
        &format!(
            "({}, {}, {})\n",
            4 * 8515 + 131,
            8 * 8515 + 131,
            (0..131).map(|i| i * (i + 1)).sum::<i32>()
        ),
    );
    assert_eq!(r.ssa_steps, 393);
}

#[test]
fn retained_pairs_are_stable_both_in_the_step_loop_and_packed_rows() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my ys = xs.map: \p -> [p]
say: (ys[0],ys[64],ys[130])"
        ),
        "([(0, 1)], [(64, 65)], [(130, 131)])\n",
    );
    assert_eq!(r.ssa_steps, 131);
    // Keep testing the ordinary Step path below the SSA threshold.
    let short = trial(
        r"my xs = (0..<17).map: \i -> (i,i+1)
my ys = xs.map: \p -> [p]
say: (ys[0],ys[8],ys[16])",
        "([(0, 1)], [(8, 9)], [(16, 17)])\n",
    );
    assert_eq!(short.ssa_steps, 0);
}

fn send(n: usize, cut: usize) -> String {
    format!(
        r"act out:
    our give: int -> int
my run n =
    my xs = (0..<n).map: \i -> (i,i+1)
    my ys = xs.map: \(x,y) -> out::give (x+y)
    ys.fold 0 \s x -> s+x
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> if v < {cut}: total(k (v+s), s+1) else: s
    ans -> ans+s
say: total(run {n}, 0)"
    )
}

#[test]
fn maps_commit_replies_or_discard_the_whole_prefix_on_a_cut() {
    let r = trial(&send(131, 300), "25807\n");
    assert_eq!((r.ssa_requests, r.ssa_stops), (131, 0));
    let r = trial(&send(131, 141), "70\n");
    assert_eq!((r.ssa_requests, r.ssa_stops), (71, 1));
}

#[test]
fn a_late_overflow_drops_unpublished_rows_and_reruns_with_large_integers() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my ys = xs.map: \(x,y) -> (x,y+9223372036854775677)
say: (ys[0], ys[130])"
        ),
        "((0, 9223372036854775678), (130, 9223372036854775808))\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (0, 1));
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_output_uses_both_words_of_every_row_and_counts_stops_past_the_prefix() {
    for (src, answer, stops, native_min) in [
        (
            r"my xs = (0..<32768).map: \i -> (i,i+1)
my ys = xs.map: \(x,y) -> (3*y-x, y+x)
say: ys.fold 0 \s (a,b) -> s+a*5+b"
                .to_owned(),
            (0..32768_i64).map(|i| 12 * i + 16).sum::<i64>(),
            0,
            3 * 32768,
        ),
        (send(32768, 12001), 6000, 1, 32768 + 6001 - 2048),
        (
            send(32768, 70000),
            32768_i64 * 32767 / 2 * 3 + 65536,
            0,
            2 * 32768 - 2048,
        ),
    ] {
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.into(), None)
            .unwrap();
        for _ in 0..2 {
            let (out, r) = p.evaluate_ssa(65536).unwrap();
            assert_eq!(out, format!("{answer}\n").as_bytes());
            assert_eq!(r.ssa_stops, stops);
            assert!(
                r.ssa_native_steps >= native_min,
                "{} < {native_min}",
                r.ssa_native_steps
            );
        }
    }
}

#[test]
fn a_cached_consumer_checks_each_window_and_seed_and_declines_unpacked_rows() {
    let mut src = String::from(ROWS);
    src.push_str(
        r"my run seed rows =
    rows.fold seed: \(a,b) (x,y) -> (a+x,b+y)
my trim items = case items:
    [_, ..inside, _] -> inside
    _ -> []
say: run (1,2) xs
say: run (7,9) (trim xs)
say: run (1,3) [",
    );
    src.push_str(&["(1,2)"; 67].join(","));
    src.push_str("]\nsay: run (3,4) xs");
    let r = trial(
        &src,
        "(8516, 8648)\n(8392, 8523)\n(68, 137)\n(8518, 8650)\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_plan_hits), (391, 2));
}

#[test]
fn loops_and_computed_indices_read_the_same_two_fields() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my run rows =
    my $s = 0
    for (x,y) in rows: &s += x+y
    $s
my step s i =
    my (x,y) = xs[std::int::mod (i*73) 131]
    s+x+y
say: (run xs, (0..<131).fold 0 step)"
        ),
        "(17161, 17161)\n",
    );
    assert_eq!(r.ssa_steps, 262);
}

#[test]
fn bad_offsets_retry_the_original_index_operation() {
    for last in ["131", "-1", "9223372036854775807"] {
        let src = format!(
            r"{ROWS}my step s i =
    my j = if i < 130: i else: {last}
    my (x,y) = xs[j]
    s+x+y
say: (0..<131).fold 0 step"
        );
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.into(), None)
            .unwrap();
        let expected = p.observe(65536).map(|v| v.0);
        assert!(expected.is_err());
        assert_eq!(p.evaluate_ssa(65536).map(|v| v.0), expected);
    }
}

#[test]
fn scalar_output_keeps_its_kind() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my floats = xs.map: \(x,y) -> 0.5*x+y
my bits = xs.map: \(x,y) -> x+y < 130
say: (floats[1], floats[130], bits[64], bits[65])"
        ),
        "(2.5, 196.0, true, false)\n",
    );
    assert_eq!(r.ssa_steps, 262);
}

#[test]
fn a_multishot_callback_sees_the_same_prefix_on_each_resume() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"act coin:
    our toss: () -> bool
my both(x: [coin] _) = catch x:
    coin::toss(), k -> both(k true) + both(k false)
my step s (x,y) = if x == 62 and coin::toss(): s+x else: s+y
say: both: xs.fold 0 step"
        ),
        "17291\n",
    );
    assert_eq!(r.ssa_requests, 0);
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_pair_generation_rebinds_the_range_and_capture_after_overflow() {
    let src = r"my gen lo off =
    my xs = (lo..<(lo+32768)).map: \i -> (i,off+i)
    (xs[0],xs[32767])
say: gen 2 10
say: gen 0 9223372036854743041
say: gen (-7) 4";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(out, b"((2, 12), (32769, 32779))\n((0, 9223372036854743041), (32767, 9223372036854775808))\n((-7, -3), (32760, 32764))\n");
    assert_eq!((r.ssa_native_steps, r.ssa_rollbacks), (65536, 1));
}

#[path = "rows.rs"]
mod rows;

#[path = "branches.rs"]
mod branches;

#[test]
fn sliced_signed_quotients_and_remainders_match_the_original_rows() {
    let src = r"my trim rows = case rows:
    [_, ..inside, _] -> inside
    _ -> []
my xs = (0..<257).map: \i -> (std::int::div (397-7*i) (-9),std::int::mod (397-7*i) (-9))
my ys = trim (trim xs)
my sum rows = rows.fold 0 \s (x,y) -> s+7*x+y
say: (sum ys,sum xs,ys[0],ys[252])";
    let r = trial(src, "(97177, 98733, (-42, 5), (153, -4))\n");
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (253 + 257, 0));
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn a_compiled_consumer_can_rebind_to_a_compact_signed_series() {
    let src = r"my sum rows = rows.fold 0 \s (x,y) -> s+7*x+y
my xs = (0..<32768).map: \i -> (i,i+1)
my ys = (0..<257).map: \i -> (std::int::div (397-7*i) (-9),std::int::mod (397-7*i) (-9))
say: (sum xs, sum ys, ys[256])";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(out, b"(4294868992, 98733, (155, 0))\n");
    assert_eq!((r.ssa_native_steps, r.ssa_rollbacks), (2 * 32768 + 257, 0));
}

#[test]
fn successive_reductions_use_the_visible_origin_and_new_seed_and_captures() {
    let src = r"my trim rows = case rows:
    [_, ..inside, _] -> inside
    _ -> []
my xs = (0..<257).map: \i -> (std::int::mod (23*i-6000) (-37),i-90)
my sum rows seed weight =
    rows.fold seed: \s (x,y) -> s+weight*x+y
my dot s (x,y) = s-x*y
my ys = trim (trim xs)
my a = sum ys 13 5
my b = xs.fold a dot
say: (a,b,sum ys b (-3),sum xs b 11)";
    let rows = (0..257_i64)
        .map(|i| ((23 * i - 6000) % -37, i - 90))
        .collect::<Vec<_>>();
    let sum =
        |xs: &[(i64, i64)], seed, weight| xs.iter().fold(seed, |s, &(x, y)| s + weight * x + y);
    let inner = &rows[2..255];
    let a = sum(inner, 13, 5);
    let b = rows.iter().fold(a, |s, &(x, y)| s - x * y);
    let expected = (a, b, sum(inner, b, -3), sum(&rows, b, 11));
    let r = trial(src, &format!("{expected:?}\n"));
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (2 * 253 + 2 * 257, 0));
}

#[test]
fn cancellation_after_overflow_must_still_retry_the_fold() {
    let src = r"my xs = (0..<131).map: \i -> (i,i)
my add s (x,y) = s+x-y
say: xs.fold 9223372036854775800 add";
    let r = trial(src, "9223372036854775800\n");
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (0, 1));
}

#[test]
fn signed_steps_preserve_comparison_edges_and_terminal_divisors() {
    let src = r"my xs = (0..<257).map: \i -> (std::int::mod (2711-37*i) (-101), i-53)
my pick s (x,y) = if x < y: s+x*y else: s-x
my run seed d = xs.fold seed: \s (x,y) -> std::int::div (s+7*x+y) d
my rem s (x,y) = std::int::mod (s-x*y) (-37)
my a = xs.fold 17 pick
my b = run a (-3)
say: (a,b,run b 7,xs.fold b rem)";
    let rows: Vec<_> = (0..257_i64)
        .map(|i| ((2711 - 37 * i) % -101, i - 53))
        .collect();
    let a = rows
        .iter()
        .fold(17, |s, &(x, y)| if x < y { s + x * y } else { s - x });
    let run = |seed: i64, d: i64| rows.iter().fold(seed, |s, &(x, y)| (s + 7 * x + y) / d);
    let b = run(a, -3);
    let r = rows.iter().fold(b, |s, &(x, y)| (s - x * y) % -37);
    let expected = (a, b, run(b, 7), r);
    let report = trial(src, &format!("{expected:?}\n"));
    assert_eq!((report.ssa_steps, report.ssa_rollbacks), (4 * 257, 0));
}

#[test]
fn division_cannot_hide_an_overflow_in_the_first_numerator() {
    let src = r"my xs = (0..<131).map: \i -> (i+1,2*i)
my step s (x,y) = std::int::div (s+x-y) 2
say: xs.fold 9223372036854775807 step";
    let expected = (0..131_i128).fold(i64::MAX as i128, |s, i| (s + (i + 1) - 2 * i) / 2);
    let r = trial(src, &format!("{expected}\n"));
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (0, 1));
}
