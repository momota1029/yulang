use super::*;

fn check(source: &str, expected_fast: usize) {
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(source.into(), None)
        .unwrap();
    let mut reference = Vec::new();
    script
        .run_with_host(&mut reference, 65536, Host::Preview)
        .unwrap();
    let mut report = Report::default();
    let answer = execute::<false>(&p.0, 65536, &mut report, None).unwrap();
    assert_eq!(answer, reference, "{source}");
    assert_eq!(report.wide_folds, expected_fast, "{source}");
    for d in [0, 1, 2, 65536] {
        assert_eq!(p.run(d), p.observe(d).map(|x| x.0), "{source} at depth {d}");
    }
}

#[test]
fn both_orders_and_shared_inputs_use_the_preceding_row() {
    for body in [
        "(if a+3 < b+5: a+3 else: b+5, if b-2 > a: a else: b-2)",
        "(b, if a+2 > b: a+2 else: b)",
        "(if i < b: b else: i, if a-4 > 2: a-4 else: 2)",
        "(if i > b: b else: i, if a < b: a else: b)",
        "(if a > b: a else: b, a+3)",
    ] {
        check(
            &format!(r"say: ((-19)..<67).fold (0,5) \(a,b) i -> {body}"),
            1,
        );
    }
    check(
        r"say: (0..<101).fold (9223372036854775807,1) \(a,b) i ->
    my x = a+3
    my y = b-2
    my best = if x > y: x else: y
    (best, if best > i: best else: i)",
        1,
    );
}

#[test]
fn tail_returns_and_integer_widths() {
    for (n, used) in [(0, 0), (63, 0), (64, 1), (97, 1)] {
        for body in [
            "if s+3 > i: s+3 else: i",
            "if s > i: i else: s",
            "if s-2 < 7: 7 else: s-2",
        ] {
            check(&format!(r"say: (0..<{n}).fold 4 \s i -> {body}"), used);
        }
    }
    check(
        r"say: (0..<100).fold 9223372036854775813 \s i -> if s+1 > i: s+1 else: i",
        1,
    );
    check(
        r"say: (0..<100).fold 170141183460469231731687303715884105727 \s i -> if s+1 > i: s+1 else: i",
        0,
    );
}

#[test]
fn incompatible_directions_or_unmatched_results_keep_the_original_loop() {
    for body in [
        "(if a < b: a else: b, if b > a: b else: a)",
        "(if a+3 < b+5: a+9 else: b+5,b)",
        "(if a < b: a else: i,b)",
        "(if a < b: a else: b,5-a)",
        "(if a < b: a else: b,a+i)",
        "(if a == b: a else: b,a+1)",
    ] {
        check(&format!(r"say: (0..<97).fold (0,5) \(a,b) i -> {body}"), 0);
    }
    check(r"say: (0..<96).fold 4.0 \s i -> if s > 2.0: s else: 2.0", 0);
    check(
        r"act ask:
    our get: int -> int
my one i = catch (ask::get i):
    ask::get x, k -> k (x+1)
    v -> v
say: (0..<81).fold 0 \s i -> if s < i: one i else: s",
        0,
    );
}
