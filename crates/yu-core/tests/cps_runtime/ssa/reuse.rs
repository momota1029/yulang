//! A new VM can reuse the generated loop, but all values are invocation-local.
use super::*;

fn source(lo: usize, hi: usize, offset: usize, seed: i64, limit: usize) -> String {
    format!(
        r#"act out:
    our give: int -> ()
my numbers(lo:int, hi:int, offset:int) =
    for i in lo..<hi: out::give (i+offset)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v == {limit}: s+100 else: total(k (), s+1)
    _ -> s
say: total(numbers({lo}, {hi}, {offset}), {seed})"#
    )
}

#[test]
fn cached_loop_rebinds_inputs_and_rolls_back_only_the_failing_invocation() {
    let cold = trial(&source(0, 32768, 0, 2, 3000), "3102\n");
    assert_eq!((cold.ssa_native_builds, cold.ssa_native_hits), (1, 0));
    assert_eq!(cold.ssa_native_steps, 3001 - 2048);

    // Starting at 7 with offset 2990 reaches the stop after three resumes.
    // The cached path can start at the first iteration without probing again.
    let early = source(7, 32776, 2990, 11, 3000);
    let r = trial(&early, "114\n");
    assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (0, 1));
    assert_eq!((r.ssa_native_steps, r.ssa_requests, r.ssa_stops), (4, 4, 1));

    // Only the stop expression overflows. Replaying with the original seed
    // must add the first three increments exactly once.
    let large = source(7, 32776, 2990, i64::MAX - 3, 3000);
    let r = trial(&large, "9223372036854775907\n");
    assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (0, 1));
    assert_eq!((r.ssa_rollbacks, r.ssa_requests, r.ssa_stops), (1, 0, 0));

    // Reusing code requires a newly checked loop. It cannot turn
    // a shorter, ineligible source range into an SSA candidate.
    for (hi, hits) in [(70, 0), (71, 1)] {
        let r = trial(&source(7, hi, 2990, 11, 3000), "114\n");
        assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (0, hits));
        assert_eq!(r.ssa_native_steps, hits * 4);
    }

    // No payload matches. This time the changed length determines the result.
    let complete = source(7, 32776, 4000, 11, 3000);
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(complete.into(), None)
        .unwrap();
    let (answer, r) = program.evaluate_ssa(65536).unwrap();
    assert_eq!(answer, b"32780\n");
    assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (0, 1));
    assert_eq!(
        (r.ssa_native_steps, r.ssa_requests, r.ssa_stops),
        (32769, 32769, 0)
    );
}

#[test]
fn embedded_constants_distinguish_plans_and_code_stays_on_its_thread() {
    let a = source(0, 32768, 0, 2, 3100);
    let b = source(0, 32768, 0, 2, 3101);
    for (src, answer) in [(&a, "3202\n"), (&b, "3203\n")] {
        let r = trial(src, answer);
        assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (1, 0));
    }
    std::thread::spawn(|| {
        let r = trial(&source(0, 32768, 0, 2, 3100), "3202\n");
        assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (1, 0));
    })
    .join()
    .unwrap();
    let r = trial(&a, "3202\n");
    assert_eq!((r.ssa_native_builds, r.ssa_native_hits), (0, 1));
    assert_eq!(r.ssa_native_steps, 3101);
}

#[test]
fn promote_recent_code_and_rebuild_the_evicted_loop() {
    let lib = Prelude::standard().unwrap();
    let run = |limit: usize, hit: bool| {
        let p = lib
            .compile_cps_program_at(source(0, 32768, 0, 2, limit).into(), None)
            .unwrap();
        let (out, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(out, format!("{}\n", limit + 102).as_bytes());
        assert_eq!(r.ssa_native_builds, usize::from(!hit));
        assert_eq!(r.ssa_native_hits, usize::from(hit));
        assert_eq!(r.ssa_native_code_bytes > 0, !hit);
        if hit {
            assert_eq!(r.ssa_native_build_nanos, 0);
        }
    };
    for key in 4000..4008 {
        run(key, false);
    }
    run(4000, true);
    run(4008, false);
    run(4000, true);
    run(4001, false);
}
