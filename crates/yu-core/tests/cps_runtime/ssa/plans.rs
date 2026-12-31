//! Short loops reuse their lowering even when no machine code is generated.
use super::*;

fn twice(src: &str, expected: &[u8], plans: usize, calls: usize) -> [Report; 2] {
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let mut reference = Vec::new();
    script
        .run_with_host(&mut reference, 65536, Host::Preview)
        .unwrap();
    assert_eq!(reference, expected);
    let reports = [plans, 0].map(|builds| {
        let (actual, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(actual, reference);
        assert_eq!(r.ssa_plan_builds, builds);
        assert_eq!(r.ssa_plan_hits, calls - builds);
        r
    });
    assert_eq!(p.observe(65536).unwrap().0, reference);
    reports
}

#[test]
fn plans_rebind_the_range_input_cell_and_handler_seed() {
    let reports = twice(
        r#"act out:
    our give: int -> int
my numbers(lo:int, hi:int, offset:int, initial:int) =
    my $a = initial
    for i in lo..<hi:
        my delta = out::give (i+offset)
        &a += delta
    $a
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 500: total(k v, s+1) else: s+v
    ans -> ans+s
say: total(numbers(0,64,0,5), 11)
say: total(numbers(7,71,491,7), 14)
say: total(numbers(10,90,3,20), 5)"#,
        b"2096\n516\n4305\n",
        1,
        3,
    );
    for r in reports {
        // Only the middle call stops, on its third request (498, 499, 500).
        assert_eq!(r.ssa_steps, 64 + 3 + 80);
        assert_eq!(r.ssa_requests, r.ssa_steps);
        assert_eq!(r.ssa_stops, 1);
        assert_eq!(r.ssa_rollbacks, 0);
    }
}

#[test]
fn the_same_producer_can_reuse_both_handler_variants() {
    let reports = twice(
        r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give i
my plus(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 5: plus(k (), s+v) else: s
    _ -> s
my minus(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 9: minus(k (), s-v) else: s
    _ -> s
say: plus(numbers 64, 7)
say: minus(numbers 64, 40)
say: plus(numbers 64, 100)
say: minus(numbers 64, 80)"#,
        b"17\n4\n110\n44\n",
        2,
        4,
    );
    for r in reports {
        assert_eq!(r.ssa_requests, 2 * (6 + 10));
        assert_eq!(r.ssa_stops, 4);
    }
}

#[test]
fn a_failed_rebound_loop_drops_its_writes_and_preserves_the_plan() {
    let reports = twice(
        r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give i
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 3: total(k (), s+1) else: s+100
    _ -> s
say: total(numbers 64, 2)
say: total(numbers 64, 9223372036854775804)
say: total(numbers 64, 14)"#,
        b"105\n9223372036854775907\n117\n",
        1,
        3,
    );
    for r in reports {
        // The overflow is in the stop expression after three private updates.
        assert_eq!(r.ssa_rollbacks, 1);
        assert_eq!(r.ssa_requests, 8);
        assert_eq!(r.ssa_stops, 2);
    }
}

#[test]
fn a_reference_can_change_which_cell_it_aliases() {
    let reports = twice(
        r#"act out:
    our give: int -> int
my numbers flag =
    my $a = 0
    my $b = 0
    my &r = if flag: &a else: &b
    for i in 0..<64:
        my delta = out::give i
        &a += delta
        &r += 1
    $a*10000+$b
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k v, s+1)
    ans -> ans+s
say: total(numbers true, 0)
say: total(numbers false, 0)
say: total(numbers true, 0)"#,
        b"20800064\n20160128\n20800064\n",
        2,
        3,
    );
    for r in reports {
        assert_eq!(r.ssa_steps, 192);
        assert_eq!(r.ssa_requests, r.ssa_steps);
    }
}

#[test]
fn a_ninth_handler_evicts_the_least_recently_used_variant() {
    let mut src = String::from(
        r"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give i
",
    );
    for i in 0..9 {
        src.push_str(&format!(
            r"my sum{i}(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 1: sum{i}(k (), s+{i}) else: s
    _ -> s
"
        ));
    }
    for i in [0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 0, 1] {
        src.push_str(&format!("say: sum{i}(numbers 64, 0)\n"));
    }
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (answer, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(answer, b"0\n1\n2\n3\n4\n5\n6\n7\n0\n8\n0\n1\n");
    assert_eq!((r.ssa_plan_builds, r.ssa_plan_hits), (10, 2));
}

#[test]
fn the_same_fold_rebinds_handlers_with_and_without_a_state_slot() {
    let reports = twice(
        r#"act ask:
    our get: () -> int
my run n = (0..<n).fold 0 \s i -> s + ask::get () + i
my fixed (f:[ask] _) = catch f:
    ask::get (), k -> fixed (k 10)
    x -> x
my count(f:[ask] _, s:int) = catch f:
    ask::get (), k -> count(k s, s+1)
    x -> x+s
say: fixed (run 64)
say: count(run 64, 2)
say: fixed (run 65)
say: count(run 64, 3)"#,
        b"2656\n4226\n2730\n4291\n",
        2,
        4,
    );
    for r in reports {
        assert_eq!((r.ssa_steps, r.ssa_requests), (257, 257));
    }
}
