use super::*;

const ONE: &str = r#"act ask:
    our get: int -> int
my walk n k a b = if n == 0: k b else: walk (n-1) k (a+n) (b+a)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> walk 64 k x 5
    v -> v * 100
"#;

fn check(src: &str, folded: usize, requests: usize) {
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let mut expected = Vec::new();
    script
        .run_with_host(&mut expected, 65536, Host::Preview)
        .unwrap();
    let mut t = Report::default();
    let actual = execute::<false>(&p.0, 65536, &mut t, None).unwrap();
    assert_eq!(actual, expected, "{src}");
    assert_eq!(t.wide_folds, folded, "{src}");
    assert_eq!(p.observe(65536).unwrap().1.requests, requests, "{src}");
}

#[test]
fn exact_arithmetic_in_both_operand_orders_and_across_integer_widths() {
    for body in ["s*3 + i", "i*7 + s*3 + 5", "i - 2*s", "s+s+i-3"] {
        check(&format!(r"say: ((-29)..<60).fold 7: \s i -> {body}"), 1, 0);
    }
    for body in [
        "s*3 + one i",
        "one i + s*3",
        "one i * 2 + i - s*3",
        "one i - s",
        "one i * 0 + s*3",
    ] {
        check(
            &format!(r"{ONE}say: ((-29)..<60).fold 9223372036854775811: \s i -> {body}"),
            1,
            89,
        );
    }
}

#[test]
fn variable_products_and_unaccounted_requests_run_normally() {
    for (body, requests) in [
        ("s*2 + i*i", 0),
        ("s*2 + one (i+1)", 89),
        ("one i + s*2 + one i", 178),
        ("s*2 + one i * i", 89),
    ] {
        check(
            &format!(r"{ONE}say: (0..<89).fold 7: \s i -> {body}"),
            0,
            requests,
        );
    }
}

#[test]
fn segments_use_the_actual_edge_depth_and_keep_counters_atomic() {
    let src = r#"act ask:
    our get: int -> int
my ping n k x = if n == 0: k x else: pong (x+1) (n-1) k
my pong x n k = if n == 0: k (x+10) else: ping (n-1) k (x+2)
my one i =
    my steps = if i > 17: 23 else: 1
    catch (ask::get i + steps):
        ask::get x, k -> ping steps k x
        v -> v * 100
say: ((-51)..<42).fold 7: \s i -> one i - s*3 + i"#;
    check(src, 1, 93);
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let compare = |program: &Program, depth, eligible| {
        let run = |debug| {
            let mut state = (0, 0, 0, 0);
            let mut report = Report::default();
            let bytes = execute_with::<false>(program, depth, &mut report, None, debug, |m| {
                state = (m.serial, m.activation, m.boundaries, m.crossings);
                true
            });
            (bytes, state, report.wide_folds, report.grouped_steps)
        };
        let (answer, state, done, rows) = run(false);
        let (ordinary, expected, _, _) = run(true);
        assert_eq!(answer, ordinary, "depth {depth}");
        assert_eq!(state, expected);
        assert_eq!(done, usize::from(eligible && answer.is_ok()));
        assert_eq!(rows, done * 93);
    };
    for depth in 0..=16 {
        compare(&p.0, depth, true);
    }
    // The first reply is -39, the first one past the cut is 85.
    // Scaling by 2^121 fits the first bias, but not the second.
    let late = src.replace(
        "one i - s*3 + i",
        "one i * 1073741824 * 1073741824 * 1073741824 * 1073741824 * 2 - s*3",
    );
    let late = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(late.into(), None)
        .unwrap();
    let plan = late
        .0
        .functions
        .iter()
        .filter_map(|f| Plan::read(&late.0, f.pc))
        .find(|p| p.request.is_some())
        .unwrap();
    assert!(plan.expr.bind(-51, -39, 1).is_some());
    assert!(plan.expr.bind(18, 85, 1).is_none());
    compare(&late.0, 65536, false);
    #[cfg(not(target_family = "wasm"))]
    {
        let mut bytes = vec![];
        p.encode(&mut bytes).unwrap();
        let decoded = crate::effect::nominal::syntax::script::cps::Program::decode(&bytes).unwrap();
        compare(&decoded.0, 65536, true);
    }
}

#[test]
fn a_column_retries_after_overflow_only_from_a_full_block() {
    // The column evaluator handles constant operands first. Its existing
    // threshold for retrying untouched blocks remains 256.
    for (n, folded) in [(255, 0), (256, 1)] {
        check(&format!(r"say: (0..<{n}).fold 7: \s i -> s*3"), folded, 0);
    }
    for (n, folded) in [(7, 0), (8, 1), (63, 1), (64, 1)] {
        check(&format!(r"say: (0..<{n}).fold 7: \s i -> s*3+i"), folded, 0);
        check(
            &format!(r"{ONE}say: (0..<{n}).fold 7: \s i -> s*3+one i"),
            folded,
            n,
        );
    }
}
