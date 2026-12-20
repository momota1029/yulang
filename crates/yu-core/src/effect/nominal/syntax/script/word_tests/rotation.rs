use super::*;

const TURN: &str = r#"my rotate(c: float, s: float, x: list float, y: list float) =
    my $top: list float = []
    my $bottom: list float = []
    my n = builtin::length x
    for j in 0..<n:
        my a = x[j]
        my b = y[j]
        &top = $top + [c*a + s*b]
        &bottom = $bottom + [c*b - s*a]
    ($top, $bottom)
"#;

#[test]
fn two_appends_preserve_values_with_literal_and_captured_weights() {
    for (x, y) in [
        ("[1.0,2.0,3.0]", "[4.0,5.0,6.0]"),
        ("[1.0]+[2.0,3.0]", "[4.0,5.0]+[6.0]"),
        ("[1.0,2.0,3.0]", "[4.0,5.0,6.0,7.0]"),
    ] {
        let src = format!("{TURN}say:rotate 2.0 3.0 ({x}) ({y})");
        let (out, _) = compare_sums(&src, 1);
        assert_eq!(out, b"([14.0, 19.0, 24.0], [5.0, 4.0, 3.0])\n");
    }
    let src = format!("{TURN}my c = 1.0+1.0\nmy s = c+1.0\nsay:rotate c s [1.0,2.0] [4.0,5.0]");
    assert_eq!(compare_sums(&src, 1).0, b"([14.0, 19.0], [5.0, 4.0])\n");
}

#[test]
fn short_column_seed_changes_and_effects_retain_ordinary_behavior() {
    let fail = format!("{TURN}say:rotate 2.0 3.0 [1.0,2.0,3.0] [4.0,5.0]");
    let err = compare_reductions(&fail, 1).1.unwrap_err();
    assert!(err.contains("index 2 out of bounds for length 2"), "{err}");
    let src = format!("{TURN}say:rotate 2.0 3.0 [1.0,2.0] [4.0,5.0]");
    let seed = src.replacen("= []", "= [42.0]", 1);
    assert_eq!(
        compare_sums(&seed, 1).0,
        b"([42.0, 14.0, 19.0], [5.0, 4.0])\n"
    );
    let changed = src.replace("c*b - s*a", "c*b - c*a");
    assert_eq!(compare_sums(&changed, 0).0, b"([14.0, 19.0], [6.0, 6.0])\n");
    let effect = src.replace("&bottom =", "say j\n        &bottom =");
    assert_eq!(
        compare_sums(&effect, 0).0,
        b"0\n1\n([14.0, 19.0], [5.0, 4.0])\n"
    );
}

#[cfg(not(target_arch = "wasm32"))]
const INSERT: &str = r#"my rotation x y =
    my r = norm x y
    if r == 0.0: (1.0, 0.0)
    else: (x/r, y/r)

my insert(rs: list (list float), input: list float) =
    my $out: list (list float) = []
    my $row = input
    my p = builtin::length rs
    for i in 0..<p:
        my pivot = rs[i]
        my row = $row
        my (c,s) = rotation pivot[i] row[i]
        my (top,bottom) = rotate c s pivot row
        &out = $out + [top]
        &row = bottom
    $out

my scalar_update r rows = rows.fold r insert
"#;

#[test]
#[cfg(not(target_arch = "wasm32"))]
fn initial_and_weighted_file_passes_match_the_original_vm() {
    // Debug lowering of the nested file callbacks exceeds 2 MiB.
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(|| {
            let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/");
            let example = include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../examples/22_variable_fit.yu"
            ));
            // Keep the original, full-column VM loop as the reference.
            // Compare both its specialized and ordinary instruction paths
            // with the blocked implementation in the actual example.
            let scalar = format!("{TURN}{INSERT}").replace('\n', "\n    ");
            let source = example.replace("qr_update", "scalar_update").replacen(
                "my empty_rows:",
                &format!("{scalar}my empty_rows:"),
                1,
            );
            let file = std::path::Path::new(dir).join("22_variable_fit.yu");
            let compile_fit = |src: &str| {
                Prelude::standard()
                    .unwrap()
                    .compile_at(src.into(), Some(&file), false)
                    .unwrap()
            };
            let mut script = compile_fit(&source);
            let paths = [format!("{dir}fit-train.csv"), format!("{dir}fit-test.csv")];
            let run = |image: &Script| {
                let mut out = Vec::new();
                image
                    .run_with_args(&mut out, 1000, Host::Native, &paths)
                    .unwrap();
                out
            };
            let accelerated = run(&script);
            let mut blocked = compile_fit(example);
            let (actual, runs) = Step::test_scale_runs(|| run(&blocked));
            assert_eq!(runs, 4 * 16, "one scale per replayed training row");
            assert_eq!(accelerated, actual);
            restore_reductions(&mut blocked);
            assert_eq!(actual, run(&blocked));

            let count = restore_reductions(&mut script);
            assert!(
                count >= 2,
                "expected both insertions, found {count} reductions"
            );
            assert_eq!(accelerated, run(&script));
        })
        .unwrap()
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e));
}
