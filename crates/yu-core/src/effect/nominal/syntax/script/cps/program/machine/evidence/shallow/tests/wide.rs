//! Use the packet path as an independent oracle. In test builds only,
//! batched_tails also distinguishes the unobserved fast path.
use super::*;

fn compare(source: &str, steps: usize, depths: &[usize]) -> Report {
    let (_, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(source.into(), None)
        .unwrap();
    let packet =
        |depth| execute_with::<false>(&p.0, depth, &mut Report::default(), None, true, |_| true);
    let (out, report) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(out, packet(65536).unwrap());
    let (observed, trace) = p.observe(65536).unwrap();
    assert_eq!(observed, out);
    assert_eq!(trace.batched_tails, 0);
    assert_eq!(report.batched_tails, steps, "{:?}", p.0.code);
    for &depth in depths {
        assert_eq!(p.run(depth), packet(depth), "depth {depth}");
    }
    #[cfg(not(target_family = "wasm"))]
    {
        let mut bytes = vec![];
        p.encode(&mut bytes).unwrap();
        let decoded = crate::effect::nominal::syntax::script::cps::Program::decode(&bytes).unwrap();
        let (result, decoded_report) = decoded.evaluate_ssa(65536).unwrap();
        assert_eq!(result, out);
        assert_eq!(decoded_report.batched_tails, steps);
    }
    report
}

#[test]
fn a_shot_does_not_take_up_a_numeric_column() {
    compare(
        r#"act ask:
    our get: int -> int
my walk n a k b c = if n == 0: k c else: walk (n-1) b k c (a+b+c)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> walk 300 0 k 0 x
    v -> 7
say: one 1"#,
        300,
        &[0, 1, 2, 8, 299, 300, 301],
    );
}

#[test]
fn an_odd_last_edge_changes_the_shot_slot_and_exit() {
    let r = compare(
        r#"act ask:
    our get: int -> int
my ping n k a b = if n == 0: k a else: pong b (a+b) (n-1) k
my pong a b n k = if n == 0: k (b+10) else: ping (n-1) k b (a+b)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> ping 513 k x 5
    v -> 0
say: one 3"#,
        512,
        &[0, 1, 2, 8, 255, 256, 257, 258, 513, 514],
    );
    assert_eq!(r.finished_suffixes, 1);
}

#[test]
fn wide_values_remain_live_after_the_resumed_suffix() {
    compare(
        r#"act ask:
    our get: int -> int
my walk k n a b = if n == 0: k b + a else: walk k (n-1) b (a+b)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> walk k 257 x 1 + x
    v -> 0
say: one 3"#,
        257,
        &[0, 1, 2, 8],
    );
}

#[test]
fn a_wide_stop_skips_the_suffix() {
    compare(
        r#"act ask:
    our get: int -> int
my walk n a k = if n == 0: a else: walk (n-1) (2*a+1) k
my one i = catch (ask::get i + 1):
    ask::get x, k -> walk 256 x k
    v -> 0
say: one 5"#,
        256,
        &[0, 1, 2, 8],
    );
}

#[test]
fn another_request_requires_exact_boundaries_even_with_a_big_reply() {
    compare(
        r#"act ask:
    our get: int -> int
my ping n k a = if n == 0: k a else: pong (2*a) (n-1) k
my pong a n k = if n == 0: k a else: ping (n-1) k (a+1)
my inner i = catch (ask::get i * 10 + ask::get i):
    ask::get x, k -> ping 513 k x
my outer (t: [ask] int) = catch t:
    ask::get x, k -> k 7 + k 9
    v -> 999
say: outer(inner 1)"#,
        0,
        &[0, 2, 8, 257, 258],
    );
}

#[test]
fn a_short_cycle_can_outgrow_a_word_before_the_matrix_threshold() {
    compare(
        r#"act ask:
    our get: int -> int
my walk k a n = if n > 0: walk k (8*a+1) (n-1) else: k a
my one i = catch (ask::get i + 5):
    ask::get x, k -> walk k x 31
say: one 1"#,
        31,
        &[0, 1, 2, 8],
    );
    compare(
        r#"act ask:
    our get: int -> int
my walk n k a b = if n == 0: k a else: walk (n-1) k b (a+b)
my one i = catch (ask::get i):
    ask::get x, k -> walk 255 k x 1
say: one 0"#,
        255,
        &[0, 1, 2, 8],
    );
}
