//! The work already completed by a short loop determines whether to compile it.
use super::*;

#[test]
fn promoted_loops_rebind_each_activation_and_rollback_only_the_failing_call() {
    let src = r"act out:
    our give: int -> ()
my numbers(lo:int, n:int) =
    for i in lo..<(lo+n): out::give i
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v == 8191: s+157 else: total(k (), s+v)
    _ -> s
my many n =
    my $a = 0
    for j in 0..<n:
        my v = total(numbers(j,128), j)
        &a += v
    $a
say: many 1024
say: total(numbers(8188,64), 7)
say: total(numbers(8188,64), 9223372036854751240)
say: total(numbers(2048,77), 5)";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();

    // Each full batch returns 129*j + sum(0..128). The third line
    // reaches i64::MAX after three resumes, then overflows on the stop.
    let expected = b"75890176\n24731\n9223372036854775964\n160627\n";
    let steps = 1024 * 128 + 4 + 77;
    for cold in [true, false] {
        let (answer, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(answer, expected);
        assert_eq!((r.ssa_steps, r.ssa_requests), (steps, steps));
        assert_eq!((r.ssa_stops, r.ssa_rollbacks), (1, 1));
        if cold {
            assert_eq!(r.ssa_native_builds, 1);
            assert!(r.ssa_native_hits >= 3);
            assert!((1..steps).contains(&r.ssa_native_steps));
        } else {
            // The failed attempt is a hit, but publishes no steps.
            assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (0, 1024 + 3));
            assert_eq!(r.ssa_native_steps, steps);
        }
    }
}

#[test]
fn early_stops_do_not_charge_the_unvisited_suffix_for_promotion() {
    let src = r"act out:
    our give: int -> ()
my numbers(lo:int, n:int) =
    for i in lo..<(lo+n): out::give i
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 8111: total(k (), s+v) else: s+13
    _ -> s
my many n =
    my $a = 0
    for j in 0..<n:
        my v = total(numbers(8110,16384), j)
        &a += v
    $a
say: total(numbers(1,64), 2)
say: many 512";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (answer, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(answer, b"2082\n4289792\n");
    assert_eq!(r.ssa_steps, 64 + 512 * 2);
    assert_eq!(r.ssa_stops, 512);
    assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (0, 0));
    assert_eq!(r.ssa_native_steps, 0);
}
