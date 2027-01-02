//! Compare the same program with both the producer and consumer disabled.
use super::*;

const EXAMPLE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../examples/19_selected_rows.yu"
));

#[test]
fn two_folds_revisit_the_same_selection_without_materializing_it() {
    for (tail, expected, forced) in [
        ("", "", 0),
        ("\nsay rows\nsay rows", "[0, 2, 4]\n[0, 2, 4]\n", 1),
    ] {
        let src = format!("{EXAMPLE}{tail}");
        let ((out, _), counts) = Step::selected_counts(|| compare_sums(&src, 3));
        assert_eq!(
            String::from_utf8(out).unwrap(),
            format!("(3, 46, 11)\n(170, 429)\n{expected}")
        );
        assert_eq!(counts, (2, forced));
    }
}

fn indexed(xs: &str, ys: &str, guard: &str, seed: &str) -> String {
    format!(
        r"use std::control::nondet::*
my xs={xs}
my ys={ys}
my size=builtin::length xs
my rows=nondet::list:
    my i=each (0..<size)
    guard ({guard})
    i
my add s i =
    my x=xs[i]
    my y=ys[i]
    s+x*y
rows.fold {seed} add"
    )
}

#[test]
fn empty_singleton_overflow_short_tail_and_binary64_order() {
    for (xs, ys, guard, seed, result, scans) in [
        ("[1,2,3]", "[1,2]", "xs[i] > 9", "7", "7", 0),
        ("[1,2,3]", "[1,2]", "xs[i] == 2", "7", "11", 1),
        ("[1,2,3]", "[1,2]", "xs[i] < 3", "7", "12", 1),
        (
            "[4294967296,1,2]",
            "[4294967296,1,2]",
            "xs[i] > 0",
            "1",
            "18446744073709551622",
            1,
        ),
        (
            "[1.0,1.0,1.0,1.0]",
            "[1.0e20,1.0,-1.0e20,3.0]",
            "xs[i] > 0.0",
            "0.0",
            "3.0",
            1,
        ),
    ] {
        let src = indexed(xs, ys, guard, seed);
        let ((_, values), counts) = Step::selected_counts(|| compare_sums(&src, 2));
        assert_eq!(values, [result], "{src}");
        assert_eq!(counts, (scans, 0), "{src}");
    }
}

#[test]
fn a_missing_selected_value_is_still_an_index_error() {
    for column in ["[5,7]", "[5,7]+[8]"] {
        let src = indexed("[1,2,3,4]", column, "xs[i] > 1", "0");
        let (_, error) = compare_reductions(&src, 2);
        assert!(error.unwrap_err().contains("Abort"));
    }
}

#[test]
fn train_and_score_with_distinct_selections_and_no_index_array() {
    let src = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/20_holdout.yu"
    ));
    let ((out, _), counts) = Step::selected_counts(|| compare_sums(src, 3));
    assert_eq!(out, b"(2/1, 3/1, 2/1, 6/1, 4/1)\n(4, 1/1, 1/2)\n");
    assert_eq!(counts, (1, 0));

    // Perturb only the evaluation targets. Training must not change.
    let changed = src
        .replace("9, 13, 21, 25", "8, 14, 20, 26")
        .replace("0, 1, 0, 1]", "0, 0, 1, 1]");
    assert_eq!(
        compare_sums(&changed, 3).0,
        b"(2/1, 3/1, 2/1, 6/1, 4/1)\n(4, 0/1, 1/1)\n"
    );
}

#[test]
fn two_resumptions_seek_back_to_the_same_success() {
    let src = r"use std::control::nondet::*
act weights:
    our get: () -> int
my both (x: [_] _) = catch x:
    weights::get(), k -> both (k 1) + both (k 2)
    n -> [n]
my xs = [0, 7, 0, 8, 0, 9]
my rows = nondet::list:
    my i = each (0..<6)
    guard (xs[i] > 0)
    i
my apply s i =
    if i == 1: s + weights::get()
    else: s*10+i
say: both: rows.fold 0 apply";
    assert_eq!(compare_sums(src, 1).0, b"[135, 235]\n");
}

#[test]
fn output_inside_the_producer_stays_on_handlers() {
    let src = r"use std::control::nondet::*
my xs=[0,2,3,1]
my rows=nondet::list:
    my i=each (0..<4)
    say i
    guard (xs[i] > 1)
    i
say rows";
    assert_eq!(compare_sums(src, 0).0, b"0\n1\n2\n3\n[1, 2]\n");
}

#[test]
fn appended_views_can_be_walked_and_read_again() {
    let src = r"use std::control::nondet::*
my xs = [0, 7, 0, 8, 0, 9]
my rows = nondet::list:
    my i = each (0..<6)
    guard (xs[i] > 0)
    i
my joined = [8] + rows + [7] + rows
for i in joined: say i
say rows[1]";
    assert_eq!(compare_sums(src, 1).0, b"8\n1\n3\n5\n7\n1\n3\n5\n3\n");
}

#[test]
fn a_mutable_cutoff_read_stays_in_the_handler() {
    let src = r"use std::control::nondet::*
my xs=[0,2,1,3,2]
my $cutoff=1
my rows=nondet::list:
    my i=each (0..<5)
    guard (xs[i] > $cutoff)
    i
&cutoff=4
say rows";
    assert_eq!(compare_sums(src, 0).0, b"[1, 3, 4]\n");
}

#[test]
fn guard_input_is_checked_before_returning_any_rows() {
    let src = indexed("[1,2]", "[4,5]", "xs[i] > 0", "0").replace("0..<size", "0..<3");
    let (_, error) = compare_reductions(&src, 2);
    assert!(error.unwrap_err().contains("Abort"));
}

#[test]
fn fallback_does_not_treat_ordinary_indices_as_a_selection() {
    let src = "my rows=[2,0,2,1]
my xs=[1,2,3]
my ys=[10,20,30]
my add s i =
    my x=xs[i]
    my y=ys[i]
    s+x*y
rows.fold 7 add";
    let ((_, values), counts) = Step::selected_counts(|| compare_sums(src, 1));
    assert_eq!(values, ["237"]);
    assert_eq!(counts, (0, 0));
}

#[test]
#[ignore = "release timing only, see tools/script-time/README.md"]
fn compare_selected_folds() {
    let input = "use std::control::nondet::*
my xs = [..(0..<1000000)]
my ys = [..(1000000..<2000000)]
my size = builtin::length xs";
    let rows = format!(
        "{input}
my rows = nondet::list:
    my i = each (0..<size)
    guard (xs[i] > 499999)
    i
my add (n, sx, sy) i =
    my x = xs[i]
    my y = ys[i]
    (n+1, sx+x, sy+y)
rows.fold (0, 0, 0) add"
    );
    let direct = compile(&format!(
        "{input}
my add (n, sx, sy) i =
    my x = xs[i]
    my y = ys[i]
    if x > 499999: (n+1, sx+x, sy+y)
    else: (n, sx, sy)
(0..<size).fold (0, 0, 0) add"
    ));
    let mut program = compile(&rows);
    let fused = program.steps.read().to_vec();
    let mut normal = fused.clone();
    let mut restored = 0;
    for step in &mut normal {
        if let Step::Sum(s) = step {
            *step = Step::Eval(s.test);
            restored += 1;
        }
    }
    assert_eq!(restored, 1);
    assert_eq!(
        direct
            .steps
            .read()
            .iter()
            .filter(|s| matches!(s, Step::Sum(_)))
            .count(),
        1
    );
    for (sample, order) in [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 1, 2]]
        .iter()
        .enumerate()
    {
        for &path in order {
            program
                .steps
                .get_mut()
                .clone_from_slice(if path == 0 { &normal } else { &fused });
            let target = if path == 2 { &direct } else { &program };
            let ((answer, elapsed), counts) = Step::selected_counts(|| {
                let start = std::time::Instant::now();
                let result = observe(target, 64);
                (result, start.elapsed())
            });
            assert_eq!(counts, (usize::from(path == 1), 0));
            assert_eq!(
                answer,
                (
                    vec![],
                    Ok(vec!["(500000, 374999750000, 874999750000)".to_owned()])
                )
            );
            println!("sample={sample} path={path} ns={}", elapsed.as_nanos());
        }
    }
}
