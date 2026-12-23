use super::*;

// Verify the kernel actually ran. Undo the loop optimization on the
// same image and compare outputs, roots, and failures.
fn compare_scale(source: &str, expected_runs: usize) -> (Vec<u8>, Vec<String>) {
    let mut script = compile(source);
    let (actual, runs) = Step::test_scale_runs(|| observe(&script, 64));
    assert_eq!(runs, expected_runs, "{source}");
    restore_reductions(&mut script);
    assert_eq!(actual, observe(&script, 64), "{source}");
    (actual.0, actual.1.unwrap())
}

#[test]
fn scale_captured_and_literal_coefficients_in_either_order() {
    for term in ["w*x", "x*w", "1.5*x", "x*1.5"] {
        let src = format!(
            "my scale(w:float, xs:list float) = xs.map (\\x -> {term})\nscale 1.5 ([1.0,2.0,3.0])"
        );
        assert_eq!(compare_scale(&src, 1).1, ["[1.5, 3.0, 4.5]"]);
    }
}

#[test]
fn scale_handles_a_view_and_leaves_empty_or_fragmented_inputs_to_the_vm() {
    let src = r#"my w = 3.0/2.0
my f (xs:list float) = xs.map (\a -> w*a)
f []
f [4.0]
f ([1.0]+[2.0,3.0])
case [99.0,4.0,6.0]:
    [_, ..xs] -> f xs
    _ -> []"#;
    assert_eq!(
        compare_scale(src, 1).1,
        ["[]", "[6.0]", "[1.5, 3.0, 4.5]", "[6.0, 9.0]"]
    );
}

#[test]
fn direct_folds_start_at_zero_only_for_empty_output() {
    let src = r#"my multiply (xs:list float) (k:float) =
    xs.fold []: \out x -> out+[x*k]
multiply [2.0,3.0,4.0] 1.5"#;
    assert_eq!(compare_scale(src, 1).1, ["[3.0, 4.5, 6.0]"]);
    let nonempty = src.replace("fold []", "fold [99.0]");
    assert_eq!(compare_scale(&nonempty, 0).1, ["[99.0, 3.0, 4.5, 6.0]"]);
}

#[test]
fn scale_effects_and_changes_stay_in_the_original_loop() {
    let src = r#"my $w=1.0
my next x =
    &w = $w+1.0
    say x
    $w*x
[1.0,2.0,3.0].map next"#;
    let (text, roots) = compare_scale(src, 0);
    assert_eq!(text, b"1.0\n2.0\n3.0\n");
    assert_eq!(roots, ["[2.0, 6.0, 12.0]"]);
}

#[test]
fn scale_uses_an_arbitrary_seed_only_once() {
    let src = r#"my xs = [5.0, 3.0, 4.0]
my w = 1.5 + 0.5
my $out = [{say "seed"; 41.0}]
my $first = true
for x in xs:
    if $first:
        &first = false
    else:
        &out = $out + [w*x]
($first, $out)"#;
    let (text, roots) = compare_scale(src, 1);
    assert_eq!(text, b"seed\n");
    assert_eq!(roots, ["()", "(false, [41.0, 6.0, 8.0])"]);
    let append = src.replace("$first = true", "$first = false");
    assert_eq!(
        compare_scale(&append, 0).1,
        ["()", "(false, [41.0, 10.0, 6.0, 8.0])"]
    );
}

#[test]
fn scale_resolves_the_coefficient_again_on_each_resume() {
    let src = r#"act choice:
    our weight: () -> float
my both (x: [_] _) = catch x:
    choice::weight(), k -> both (k 2.0) + both (k 3.0)
    n -> [n]
my xs = [1.0, 2.0, 3.0]
both: {my w = choice::weight(); xs.map (\x -> w*x)}"#;
    assert_eq!(
        compare_scale(src, 2).1,
        ["[[2.0, 4.0, 6.0], [3.0, 6.0, 9.0]]"]
    );
}
