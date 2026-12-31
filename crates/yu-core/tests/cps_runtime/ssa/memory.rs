use super::*;

#[test]
fn visits_stop_at_the_live_queue_length() {
    let src =
        include_str!("../../../../../notes/verification/2026-12-31-call-windows/daily/bfs.yu");
    let r = trial(src.strip_prefix("use std::time::*\n").unwrap(), "24360\n");
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (562, 0));
}

#[test]
fn published_prefixes_and_original_aliases_are_distinct() {
    let src = r"my run () =
    my $q = [0]
    my saved = $q
    my $seen = (0..<300).map \_ -> 0
    my initial = $seen
    my $total = 0
    for i in 0..<300:
        if i == builtin::length $q: last
        my x = $q[i]
        &seen[x] = $seen[x]+1
        if x < 134: &q += [x+1]
        &total = $total+$seen[x]
    ($total,builtin::length $q,$q[134],$seen[134],$seen[135],initial[134],saved)
say: run()";
    let r = trial(src, "(135, 135, 134, 1, 0, 0, [0])\n");
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (136, 0));
}

#[test]
fn stale_load_does_not_read_a_new_version() {
    let src = r"my run () =
    my $q = [0]
    my $s = 0
    for i in 0..<100:
        my old = $q
        &q += [i]
        &s = $s+builtin::length old
    ($s,builtin::length $q)
say: run()";
    trial(src, "(5050, 101)\n");
}

#[test]
fn later_overflow_discards_the_entire_queue_and_array() {
    let src = r"my run () =
    my $q = [1]
    my $xs = [0]
    my $s = 9223372036854775750
    for i in 0..<100:
        &xs[0] = $xs[0]+1
        &q += [i]
        &s = $s+1
    ($s,$xs[0],builtin::length $q)
say: run()";
    let r = trial(src, "(9223372036854775850, 100, 101)\n");
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (0, 1));
}

#[test]
fn queue_state_follows_the_resumed_edge_and_the_local_exit() {
    let r = trial(
        r#"act out:
    our give: int -> int
my numbers n =
    my $q = [0]
    my $s = 0
    for i in 0..<n:
        if i == 100: last
        &q += [$q[i]+1]
        my delta = out::give $q[i+1]
        &s += delta
    $s
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+1), s+v)
    ans -> ans+s
say: total(numbers 256, 0)"#,
        "10200\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_requests, r.ssa_stops), (101, 100, 0));
}

#[test]
fn a_cut_drops_the_queue_without_running_the_suffix() {
    let r = trial(
        r#"act out:
    our give: int -> ()
my numbers n =
    my $q = [0]
    for i in 0..<n:
        &q += [$q[i]+1]
        out::give $q[i+1]
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 10: total(k (), s+v) else: s
    _ -> s
say: total(numbers 256, 0)"#,
        "45\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_requests, r.ssa_stops), (10, 10, 1));
}

#[test]
fn rebind_uses_visible_slices_and_distinct_cells_with_the_same_initial_storage() {
    let src = r"my run xs n =
    my $left = xs
    my $right = xs
    for i in 0..<n:
        if i == builtin::length $left: last
        &left[i] = $right[i]+2
        &right[i] = $right[i]+$left[i]
    ($left[0],$right[0],xs[0],$right[(builtin::length $right)-1])
my trim xs = case xs:
    [_, ..inside, _] -> inside
    _ -> []
say: (run (trim [..(5..<10)]) 100,run [..(12..<80)] 100)";
    let r = trial(src, "((8, 14, 6, 18), (14, 26, 12, 160))\n");
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (4 + 69, 0));
    assert!(r.ssa_plan_hits > 0);
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_queue_uses_the_live_length_and_returns_header_state() {
    let src =
        include_str!("../../../../../notes/verification/2026-12-31-call-windows/daily/bfs.yu");
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.strip_prefix("use std::time::*\n").unwrap().into(), None)
        .unwrap();
    for _ in 0..16 {
        assert_eq!(p.run(65536).unwrap(), b"24360\n");
    }
    let (answer, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(answer, b"24360\n");
    assert_eq!((r.ssa_native_steps, r.ssa_rollbacks), (562, 0));
    assert!(r.ssa_native_hits > 0);
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_rebinding_and_retry_after_the_last_push() {
    let src = r"my run initial seed =
    my $q = initial
    my $s = seed
    for i in 0..<2048:
        &q += [$q[i]+1]
        &s += 1
    (builtin::length $q,$q[2048],$s)
say: run [0] 0
say: run [1,2] 17
say: run [0] 9223372036854773760";
    let expected = b"(2049, 2048, 2048)\n(2050, 1025, 2065)\n(2049, 2048, 9223372036854775808)\n";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for _ in 0..9 {
        assert_eq!(p.run(65536).unwrap(), expected);
    }
    let (out, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(out, expected);
    assert_eq!(
        (r.ssa_native_steps, r.ssa_native_hits, r.ssa_rollbacks),
        (4096, 3, 1)
    );
}

#[test]
fn a_late_local_exit_must_preserve_current_iteration_writes() {
    let src = r"my run n =
    my $q = [0]
    my $total = 0
    for i in 0..<n:
        &q += [i]
        &total += i
        if i == 15: last
    ($total,$q[16],builtin::length $q)
say: run 100";
    trial(src, "(120, 15, 17)\n");
}

#[test]
fn a_bound_neighbour_list_reaches_the_same_exit() {
    let src =
        include_str!("../../../../../notes/verification/2026-12-31-call-windows/daily/bfs.yu");
    let moves = "[(1,0),(0-1,0),(0,1),(0,0-1)]";
    let body = src.strip_prefix("use std::time::*\n").unwrap();
    assert!(body.contains(moves));
    let src = format!("my moves = {moves}\n{}", body.replace(moves, "moves"));
    let r = trial(&src, "24360\n");
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (562, 0));
}

#[test]
fn short_rows_rebind_values_and_check_the_visible_count() {
    let r = trial(
        r"my trim xs = case xs:
    [_, ..inside, _] -> inside
    _ -> []
my run xs =
    my $s = 0
    for _ in 0..<100:
        for (x,y) in xs: &s += x*10+y
    $s
say: (run [(1,2),(3,4)], run (trim [(0,0),(5,6),(7,8),(0,0)]), run [(9,0)])",
        "(4600, 13400, 9000)\n",
    );
    assert_eq!(r.ssa_steps, 300);
    assert!(r.ssa_plan_hits > 0);
}

#[test]
fn inner_fold_of_a_bound_list_can_also_index_the_column() {
    let r = trial(
        r"my run xs =
    my $s = 0
    for i in 0..<100:
        my t = xs.fold 0 \a x -> a+x
        &s += t+xs[std::int::mod i 2]
    $s
say: (run [1,2,3],run [4,5,6],run [7,8])",
        "(750, 1950, 2250)\n",
    );
    assert_eq!(r.ssa_steps, 300);
    assert!(r.ssa_plan_hits > 0);
}

#[test]
fn a_large_integer_on_reentry_cannot_reuse_small_tuple_fields() {
    trial(
        r"my run xs =
    my $s = 0
    for _ in 0..<100:
        for (x,y) in xs: &s += x+y
    $s
say: (run [(1,2),(3,4)],run [(1,2),(3,9223372036854775808)])",
        "(1000, 922337203685477581400)\n",
    );
}

#[test]
fn sparse_updates_follow_the_handler_and_local_exit() {
    let r = trial(
        r"act out:
    our give: int -> int
my loop_over n =
    my $xs = (0..<4096).map \_ -> 0
    my $s = 0
    for i in 0..<n:
        if i == 16: last
        &xs[i] = $xs[i]+i+1
        my delta = out::give $xs[i]
        &s += delta
    $s+$xs[15]
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+1), s+v)
    ans -> ans+s
say: total(loop_over 4096, 0)",
        "304\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_requests, r.ssa_rollbacks), (17, 16, 0));
}

#[test]
fn overflow_after_repeated_writes_retries_from_the_original_array() {
    let r = trial(
        r"my run seed =
    my $xs = (0..<4096).map \_ -> 0
    my $s = seed
    my $q = [1]
    for i in 0..<4096:
        if i == 8: last
        &q += [i]
        &xs[42] = $xs[42]+1
        &s += 1
    ($s,$xs[42],builtin::length $xs,builtin::length $q)
say: run 9223372036854775800",
        "(9223372036854775808, 8, 4096, 9)\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (0, 1));
}

#[test]
fn a_sparse_result_survives_a_second_loop_and_dense_fold() {
    let src = r"my run n =
    my $xs = (0..<2048).map \_ -> (0-1)
    &xs[2] = 8
    my $q = [1]
    for i in 0..<2048:
        if i == n: last
        &xs[i] = $xs[i]+1
        &q += [$xs[i]]
    my saved = $xs
    for i in 0..<2048:
        if i == 2: last
        &xs[i] = $xs[i]+7
        &q += [$xs[i]]
    my before = saved.fold 0 \s x -> s+x
    my after = $xs.fold 0 \s x -> s+x
    &xs[2] = 33
    (saved[2],$xs[2],saved[0],$xs[0],before,after,builtin::length $q)
say: run 16
say: run 17";
    let r = trial(
        src,
        "(9, 33, 0, 7, -2023, -2009, 19)\n(9, 33, 0, 7, -2022, -2008, 20)\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (41, 0));
}

#[test]
fn appending_once_can_read_the_same_index_from_different_versions() {
    let src = r"my run seed shift =
    my $q = seed
    my $s = 0
    for i in 0..<64:
        &q += [$q[i]+1]
        &s += $q[i+shift]
    ($s, $q[64], builtin::length $q, seed)
say: (run [0] 1, run [1,10] 1, run [2,20] 2)";
    let r = trial(
        src,
        "((2080, 64, 65, [0]), (1376, 33, 66, [1, 10]), (1760, 34, 66, [2, 20]))\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (192, 0));
    assert!(r.ssa_plan_hits > 0);
}

#[test]
fn overflow_after_an_append_restarts_without_publishing_partial_state() {
    let src = r"my run () =
    my $q = [0]
    my $s = 9223372036854775750
    for i in 0..<100:
        &q += [$q[i]+1]
        &s += $q[i+1]
    ($s, $q[100], builtin::length $q)
say: run()";
    let r = trial(src, "(9223372036854780800, 100, 101)\n");
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (0, 1));
}

#[test]
fn moving_addresses_still_check_intermediate_arithmetic() {
    let src = r"my run n =
    my $q = [0]
    for i in 0..<n:
        my pos = (i + 9223372036854775807) - 9223372036854775807
        &q += [$q[pos]+1]
    ($q[n], builtin::length $q)
say: run 80";
    let r = trial(src, "(80, 81)\n");
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (0, 1));
}
