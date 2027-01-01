use super::*;
use std::cell::Cell;

thread_local! {
    pub(super) static EXECUTE: Cell<bool> = const { Cell::new(false) };
    pub(super) static SCALARS: Cell<usize> = const { Cell::new(0) };
    pub(super) static MAX_ROWS: Cell<usize> = const { Cell::new(0) };
    pub(super) static HITS: Cell<usize> = const { Cell::new(0) };
    pub(super) static PREPARATIONS: Cell<usize> = const { Cell::new(0) };
    pub(super) static EXPANSIONS: Cell<usize> = const { Cell::new(0) };
}

fn doubling(n: usize, typed: bool) -> String {
    let param = if typed { "(x:list int):list int" } else { "x" };
    let mut text = format!("my f0 {param} = x\n");
    for i in 0..n {
        text.push_str(&format!("my f{} {param} = f{i} (f{i} x)\n", i + 1));
    }
    format!("{text}say: f{n} [7]")
}

#[test]
fn each_pure_forwarding_body_is_expanded_once() {
    let lib = Prelude::standard().unwrap();
    for typed in [true, false] {
        for n in [4, 7, 10] {
            HITS.set(0);
            EXPANSIONS.set(0);
            PREPARATIONS.set(0);
            lib.check_at(doubling(n, typed).into(), None, true).unwrap();
            assert_eq!(PREPARATIONS.get(), n + 1, "n={n}, typed={typed}");
            assert_eq!(HITS.get(), n, "n={n}, typed={typed}");
            assert_eq!(EXPANSIONS.get(), n + 1, "n={n}, typed={typed}");
        }
    }
}

// The CLI never executes a summary. Let the regular VM observe its
// projected slots in tests, including after rebinding to a new argument.
fn compare(source: &str) -> usize {
    let lib = Prelude::standard().unwrap();
    let run = |share| {
        EXECUTE.set(share);
        HITS.set(0);
        let (script, types) = lib.inspect_at(source.into(), None).unwrap();
        let mut output = Vec::new();
        script.run(&mut output, 65536).unwrap();
        EXECUTE.set(false);
        (types, output, script.warnings().to_vec())
    };
    let ordinary = run(false);
    assert_eq!(HITS.get(), 0);
    assert_eq!(ordinary, run(true), "{source}");
    HITS.get()
}

#[test]
fn projections_use_the_current_arguments_and_layout() {
    for source in [
        "my flip p = (p.1,p.0)\nmy twice x = flip (flip x)\nsay: (twice (1,2),twice (3,4))",
        "my flip (p:(int,int)):(int,int) = (p.1,p.0)\nsay: (flip (1,2),flip (3,4))",
        "my keep x = x\nsay: (keep 1,keep \"a\",keep 4,keep \"b\")",
        "my keep (x:((int))) = x\nsay: (keep 1,keep 2)",
        "my turn x y = (y,x,y)\nmy via x y = turn(y,x)\nsay: (via 1 2,via 3 4)",
        "my take x y = y\nmy last p = take p.0 p.1\nsay: (last (5,2),last (3,9))",
        "my forward (x:list int):list int = x\nsay: (forward [1],forward [2,3])",
        "my keep x = x\nmy z = 1+2\nsay: (keep 1,keep z,keep 4,keep z)",
        "my pair x = (x,x)\nsay: (pair [7],pair [8,9])",
    ] {
        assert!(compare(source) > 0, "{source}");
    }
}

#[test]
fn an_unsupported_argument_does_not_disable_sharing_for_later_calls() {
    let lib = Prelude::standard().unwrap();
    PREPARATIONS.set(0);
    EXPANSIONS.set(0);
    lib.check_at("my keep x = x\nsay: (keep {n:1}).n".into(), None, false)
        .unwrap();
    assert_eq!(PREPARATIONS.get(), 1);
    assert_eq!(EXPANSIONS.get(), 0);
    let source = "my keep x = x\nsay: ((keep {n:1}).n,keep 1,keep 2)";
    PREPARATIONS.set(0);
    HITS.set(0);
    lib.check_at(source.into(), None, false).unwrap();
    assert_eq!(PREPARATIONS.get(), 1);
    assert_eq!(HITS.get(), 1);
}

#[test]
fn conversions_computations_and_mutations_keep_ordinary_expansion() {
    for source in [
        "my widen (p:(int,int)):(float,int) = p\nsay: (widen (1,2),widen (3,4))",
        "my tell x = { say x; x }\nsay: (tell 1,tell 2)",
        "my fresh x = {my $y=x; &y=$y+1; $y}\nsay: (fresh 1,fresh 2)",
        "my as_array (x:array int) = x\nsay: (as_array [2],as_array [3])",
        "my get x = x[0]\nsay: (get [2],get [4])",
    ] {
        assert_eq!(compare(source), 0, "{source}");
    }
}

#[test]
fn too_deep_reenters_the_original_body_at_the_same_site() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let lib = Prelude::standard().unwrap();
            let mut text = String::from("my f0 (x:list int) = x\n");
            for i in 0..bindings::CALL_LIMIT {
                text.push_str(&format!("my f{} (x:list int) = f{i} x\n", i + 1));
            }
            let last = bindings::CALL_LIMIT;
            let good = format!("{text}say: f{} [1]", last - 1);
            lib.check_at(good.clone().into(), None, false).unwrap();
            let bad = format!("{good}\nsay: f{last} [2]");
            let expected = lib.compile_script(bad.clone().into()).err().unwrap();
            let found = lib.check_at(bad.into(), None, false).unwrap_err();
            assert_eq!(found, expected);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn empty_lists_do_not_inherit_a_previous_layout() {
    let source = "my pair x = (x,x)\nsay: (pair [1],pair [],pair [3],pair [])";
    assert!(compare(source) > 0);
}

#[test]
fn a_duplicated_product_needs_one_row_per_level() {
    MAX_ROWS.set(0);
    let lib = Prelude::standard().unwrap();
    HITS.set(0);
    EXPANSIONS.set(0);
    let mut s = String::from("my f0 x = x\n");
    for i in 0..7 {
        s.push_str(&format!("my f{} x = (f{i} x,f{i} x)\n", i + 1));
    }
    s.push_str("say: (f7 1).0.0.0.0.0.0.0");
    lib.check_at(s.into(), None, false).unwrap();
    assert_eq!(MAX_ROWS.get(), 7);
    assert_eq!(HITS.get(), 7);
    assert_eq!(EXPANSIONS.get(), 8);
}

#[test]
fn a_discarded_argument_is_still_pinned_on_the_second_call() {
    let lib = Prelude::standard().unwrap();
    let source = "my discard (xs:list int) y = y
my via xs y = discard xs y
my a = [1]
my b = [2]
say: (via a [5],via b [6])
my c:list float = b
say c";
    let expected = lib.compile_script(source.into()).err().unwrap();
    assert_eq!(&source[expected.range.clone()], "b");
    for types in [false, true] {
        let found = lib.check_at(source.into(), None, types).unwrap_err();
        assert_eq!(found, expected);
    }
}

fn arithmetic(depth: usize, param: &str, body: &str, seed: &str) -> String {
    let mut source = format!("my f0 {param} = {body}\n");
    for k in 0..depth {
        source.push_str(&format!("my f{} {param} = f{k} (f{k} x)\n", k + 1));
    }
    format!("{source}say: f{depth} {seed}")
}

#[test]
fn private_products_and_local_bindings_are_checked_once_per_layout() {
    let lib = Prelude::standard().unwrap();
    for (param, body, seed) in [
        ("x", "(x.0 + 1,x.1 * 2)", "(1+2,3+4)"),
        ("x", "\n    my y = x.0 + 1\n    (y,y)", "(1+2,3+4)"),
        ("x", "((x.0.0 + 1,x.0.1 * 2),x.1 + 1)", "((1+2,3+4),5+6)"),
        (
            "(x:int):int",
            "\n    my a = x+1\n    my b = a*2\n    a+b",
            "(1+2)",
        ),
    ] {
        for n in [3, 8] {
            let source = arithmetic(n, param, body, seed);
            HITS.set(0);
            EXPANSIONS.set(0);
            lib.check_at(source.into(), None, true).unwrap();
            assert_eq!(EXPANSIONS.get(), n + 1, "{body} depth={n}");
            assert_eq!(HITS.get(), n, "{body} depth={n}");
        }
    }
}

#[test]
fn product_check_observes_later_inputs_and_leaves_execution_intact() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "pub f x = (x.0 + 1,x.1 * 2)\nsay: (f (1,2),f (3,4),f (1.5,2.5),f (0.5,1.5))",
        "pub f x =\n    my v = x+1\n    ((v,v),v*2)\nsay: (f 4,f 8)",
        "pub f a b = ((a+b,b-a),a*b)\nmy g x = (f x 3).0\nsay: (g 1,g 2)",
    ] {
        let (script, types) = lib.inspect_at(source.into(), None).unwrap();
        HITS.set(0);
        let (warnings, got) = lib.check_at(source.into(), None, true).unwrap();
        assert_eq!(warnings, script.warnings());
        assert_eq!(types, got);
        assert!(HITS.get() > 0, "{source}");
        assert_eq!(compare(source), 0);
    }
    for source in [
        "my f x = (x.0+1,x.1*2)\nsay: (f (1,2),f (3,4),f (5,true))",
        "my f x = (x.0+1,x.1*2)\nsay: (f (1,2),f (3,4),f 5)",
        "my f x =\n    my v = x+1\n    (v,v)\nsay: f 1\nmy fail:bool = (f 3).1",
    ] {
        let want = lib.compile_script(source.into()).err().expect(source);
        assert_eq!(lib.check_at(source.into(), None, true).unwrap_err(), want);
    }
}

#[test]
fn scalar_check_shares_computed_calls() {
    let lib = Prelude::standard().unwrap();
    for (param, body, seed) in [
        ("(x:int):int", "x * x + 1", "(1+2)"),
        ("(x:int):int", "if x < 1: x + 2 else: x - 1", "(1+2)"),
        ("(x:int):int", "if x < 1: 1 else: x", "3"),
        ("x", "if x < 1: x + 2 else: x - 1", "3"),
        (
            "(x:float):float",
            "if x < 1.0: x + 2.0 else: x * 0.5",
            "3.0",
        ),
    ] {
        for n in [4, 7, 10] {
            let source = arithmetic(n, param, body, seed);
            HITS.set(0);
            EXPANSIONS.set(0);
            lib.check_at(source.into(), None, true).unwrap();
            // A literal first argument and its computed result have two
            // different layouts. Otherwise one expansion per definition.
            let expected = if seed.starts_with('(') {
                n + 1
            } else {
                2 * n + 1
            };
            assert_eq!(EXPANSIONS.get(), expected, "{param} {body} depth={n}");
            assert!(HITS.get() >= n, "{param} {body} depth={n}");
        }
    }
}

#[test]
fn checking_both_arms_preserves_the_report_and_later_errors() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "pub f x = if x < 1: x + 2 else: x - 1\nsay: (f 1,f 3,f 1.5,f 2.5)",
        "pub f x y = if x < y: x + y else: x - y\nsay: (f 1 2,f 3 2)",
        "pub f x = x / 2\nsay: (f 1,f 3,f 2.0,f 4.0)",
        "pub f x = x + 1\nmy g x = f (f x)\nsay: (g 2,g 3)",
        "pub f x = x * x\nmy $a = [1,2]\n&a[0] = f 3\n&a[1] = f 4\nsay $a",
    ] {
        let (image, types) = lib.inspect_at(source.into(), None).unwrap();
        for requested in [true, false] {
            HITS.set(0);
            let (warnings, actual) = lib.check_at(source.into(), None, requested).unwrap();
            assert_eq!(warnings, image.warnings());
            assert_eq!(actual, if requested { types.clone() } else { vec![] });
            assert!(HITS.get() > 0, "{source}");
        }
    }
    for source in [
        "my f x = if x < 1: x + 2 else: x - 1\nsay: (f 1, f 2, f true)",
        "my f x = x + 1\nsay: (f 1, f 2)\nmy invalid:bool = f 3",
        "my f x = x / 2\nsay: f 1\nmy invalid:int = f 4",
        "my f x = if x < 1: x + 1 else: x + true\nsay: (f 0,f 2)",
    ] {
        let expected = lib.compile_script(source.into()).err().expect(source);
        for requested in [true, false] {
            assert_eq!(
                lib.check_at(source.into(), None, requested).unwrap_err(),
                expected,
                "{source}"
            );
        }
    }
}

#[test]
fn scalar_checks_keep_computations_out_of_the_execution_driver() {
    for source in [
        "my f x = if x < 1: x + 2 else: x - 1\nsay: (f 1,f 3)",
        "my f x = x * x + 1\nsay: (f 2,f 3)",
    ] {
        assert_eq!(compare(source), 0, "{source}");
    }
}

#[test]
fn scalar_check_preserves_the_first_failing_entry() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let lib = Prelude::standard().unwrap();
            let mut text = String::from("my f0 (x:int) = if x < 1: x + 2 else: x - 1\n");
            for i in 0..bindings::CALL_LIMIT {
                text.push_str(&format!("my f{} (x:int) = f{i} x\n", i + 1));
            }
            let last = bindings::CALL_LIMIT;
            text.push_str(&format!("say: f{} 1\nsay: f{last} 2", last - 1));
            let expected = lib.compile_script(text.clone().into()).err().unwrap();
            let found = lib.check_at(text.into(), None, false).unwrap_err();
            assert_eq!(found, expected);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "inspect sharing on full standard library clients"]
fn scalar_sharing_in_clients() {
    let lib = Prelude::standard().unwrap();
    for (name, text) in [
        (
            "report",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../notes/verification/2026-12-30-embedded-headers/report.yu"
            )),
        ),
        (
            "pcatools",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../examples/bioc/pcatools.yu"
            )),
        ),
    ] {
        SCALARS.set(0);
        lib.check_at(text.into(), None, false).unwrap();
        eprintln!("{name} scalar summaries reused: {}", SCALARS.get());
    }
}

#[test]
fn mixed_products_compose_across_nested_applications() {
    let lib = Prelude::standard().unwrap();
    for (body, seed) in [
        ("(x.0,x.1 + 1)", "(1,2+3)"),
        ("(x.0,x.1 + 1)", "(1+2,3+4)"),
        ("\n    my y = x.0\n    (y,x.1 + 1)", "(1,2+3)"),
    ] {
        for depth in [3, 8] {
            let source = arithmetic(depth, "x", body, seed);
            HITS.set(0);
            EXPANSIONS.set(0);
            lib.check_at(source.into(), None, true).unwrap();
            assert_eq!(EXPANSIONS.get(), depth + 1, "{body} seed={seed}");
            assert_eq!(HITS.get(), depth, "{body} seed={seed}");
        }
    }
}

#[test]
fn mixed_products_preserve_diagnostics_and_leave_execution_alone() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "pub f x = (x,x+1,x)\nsay: (f 2,f 3,f 1.5,f 2.5)",
        "pub f x =\n    my y = x+1\n    ((x,y),y,x)\nsay: (f 2,f 3)",
        "pub f x y = (y,x+y,x)\nsay: (f 1 1,f 3 4)",
    ] {
        let (script, types) = lib.inspect_at(source.into(), None).unwrap();
        HITS.set(0);
        let (warnings, got) = lib.check_at(source.into(), None, true).unwrap();
        assert_eq!(warnings, script.warnings());
        assert_eq!(types, got);
        assert!(HITS.get() > 0, "{source}");
        assert_eq!(compare(source), 0);
    }
    for source in [
        "my f x = (x,x+1)\nsay: (f 1,f 2,f true)",
        "my f x = (x,x+1)\nsay: f 1\nmy fail:bool = (f 2).0",
        "my f x = (x,x/2)\nsay: f 1\nmy fail:int = (f 2).1",
    ] {
        let expected = lib.compile_script(source.into()).err().expect(source);
        assert_eq!(
            lib.check_at(source.into(), None, true).unwrap_err(),
            expected
        );
    }
}

#[test]
fn an_equal_constant_does_not_certify_an_argument_coordinate() {
    let lib = Prelude::standard().unwrap();
    HITS.set(0);
    let source = "my f x = (1,x+1)\nsay: (f 1,f 2)";
    lib.check_at(source.into(), None, true).unwrap();
    assert_eq!(HITS.get(), 0);
}

#[test]
fn wide_mixed_products_compose_with_fresh_private_reads() {
    let lib = Prelude::standard().unwrap();
    let tuple = (0..72).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
    let seed = format!("(1+2,({tuple}))");
    let body = "(builtin::int_mod x.0 17, x.1)";
    for n in [2, 6, 10] {
        let source = arithmetic(n, "x", body, &seed);
        EXPANSIONS.set(0);
        SCALARS.set(0);
        lib.check_at(source.into(), None, true).unwrap();
        assert_eq!(EXPANSIONS.get(), n + 1);
        assert_eq!(SCALARS.get(), n);
    }

    let bad =
        format!("my f x = {body}\nsay: ((f {seed}).0,(f (4+5,({tuple}))).1.71)\nmy bad:bool = 123");
    let expected = lib.compile_script(bad.clone().into()).err().unwrap();
    assert!(bad[expected.range.clone()].contains("123"), "{expected:?}");
    SCALARS.set(0);
    assert_eq!(lib.check_at(bad.into(), None, true).unwrap_err(), expected);
    assert_eq!(SCALARS.get(), 1);
}

#[test]
fn shared_wide_inputs_require_symbolic_alias_checks() {
    let tuple = (0..36).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
    let source =
        format!("my f x = (x.0.0 + 1, x.1)\nmy t = ({tuple})\nsay: ((f (t,t)).0,(f (t,t)).0)");
    SCALARS.set(0);
    Prelude::standard()
        .unwrap()
        .check_at(source.into(), None, true)
        .unwrap();
    assert_eq!(SCALARS.get(), 0);
}

#[test]
fn shared_wide_results_are_not_scalar_trees() {
    let tuple = (0..36).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
    let source = format!(
        "my f x = (builtin::int_mod x.0 17, x.1, x.1)\nsay: ((f (1+2,({tuple}))).1.0,(f (4+5,({tuple}))).2.35)"
    );
    SCALARS.set(0);
    Prelude::standard()
        .unwrap()
        .check_at(source.into(), None, true)
        .unwrap();
    assert_eq!(SCALARS.get(), 0);
}

#[test]
fn wide_forwarding_observes_the_product_once_per_definition() {
    let lib = Prelude::standard().unwrap();
    let tuple = (0..72).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
    for n in [2, 6, 10] {
        HITS.set(0);
        EXPANSIONS.set(0);
        let s = doubling(n, false).replace("[7]", &format!("({tuple})"));
        lib.check_at(s.into(), None, false).unwrap();
        assert_eq!(HITS.get(), n);
        assert_eq!(EXPANSIONS.get(), n + 1);
    }
}

#[test]
fn wide_aliases_do_not_identify_two_independent_parent_coordinates() {
    let tuple = (0..20).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
    let s = format!(
        "my pick a b c d = b.0\nmy via x y = pick x y x y\nmy p = ({tuple})\nmy q = (88,{})\nsay: (via p p,via p q,via q p)",
        &tuple[2..]
    );
    assert!(compare(&s) > 0);
}

#[test]
fn shared_arguments_and_different_values_are_rebound() {
    let mut s = String::from("my flip p = (p.1,p.0)\nmy a0 = (1,1)\nmy b0 = (2,3)\n");
    for i in 0..6 {
        for name in ["a", "b"] {
            s.push_str(&format!("my {name}{} = ({name}{i},{name}{i})\n", i + 1));
        }
    }
    s.push_str("say: ((flip a6).0.0.0.0.0.0,(flip b6).1.0.0.0.0.0)");
    assert!(compare(&s) > 0);
}

#[test]
fn a_primitive_body_has_only_input_requirements_on_recheck() {
    let lib = Prelude::standard().unwrap();
    for (body, seed) in [
        ("builtin::str_trim x", r#"" hello ""#),
        ("builtin::str_trim (builtin::str_trim x)", r#"" hello ""#),
        ("builtin::int_mod x 17", "99"),
    ] {
        for n in [2, 5, 9] {
            let source = arithmetic(n, "x", body, seed);
            SCALARS.set(0);
            EXPANSIONS.set(0);
            lib.check_at(source.into(), None, false).unwrap();
            assert_eq!(EXPANSIONS.get(), 2 * n + 1, "{body} at {n}");
            assert!(SCALARS.get() >= n - 1, "{body}");
        }
    }
}

#[test]
fn receiver_and_local_observations_are_checked_at_each_layout() {
    let lib = Prelude::standard().unwrap();
    for src in [
        r#"our first = " a ".trim
our second = " b ".trim"#,
        r#"my outer a =
    my shift x = x+a
    (shift 1,shift 2,shift 4)
our first = outer 2
our second = outer 2.0"#,
    ] {
        let ordinary = lib.inspect_at(src.into(), None).unwrap().1;
        SCALARS.set(0);
        let (_, types) = lib.check_at(src.into(), None, true).unwrap();
        assert_eq!(types.len(), 2, "{types:?}");
        assert!(types.iter().all(|(_, t)| t.is_some()), "{types:?}");
        if src.contains("shift") {
            assert_ne!(types[0].1, types[1].1, "{types:?}");
        }
        assert_eq!(types, ordinary);
        assert!(SCALARS.get() > 0, "{src}");
    }
}

#[test]
fn a_later_mismatch_after_primitive_calls_keeps_its_diagnostic() {
    let lib = Prelude::standard().unwrap();
    for source in [
        r#"my f x = builtin::str_trim x
say: (f " a ", f " b ", f true)"#,
        "my f x = builtin::int_mod x 17\nsay: f 3\nmy bad:bool = f 9",
        "my f x = (x,builtin::int_mod x 17)\nsay: f 3\nmy bad:bool = (f 9).1",
    ] {
        let expected = lib.compile_script(source.into()).err().expect(source);
        for types in [false, true] {
            assert_eq!(
                lib.check_at(source.into(), None, types).unwrap_err(),
                expected
            );
        }
    }
}

#[test]
fn primitive_products_rebind_external_leaves_and_share_internal_slots() {
    let lib = Prelude::standard().unwrap();
    for src in [
        r#"my f x = builtin::str_partition x "."
our first = f "a.b"
our second = f "none""#,
        "my f x = (builtin::int_mod x.0 17,x.1)\nour first = f (9,9)\nour second = f (34,11)",
    ] {
        let (script, expected) = lib.inspect_at(src.into(), None).unwrap();
        SCALARS.set(0);
        let (warnings, types) = lib.check_at(src.into(), None, true).unwrap();
        assert_eq!(warnings, script.warnings());
        assert_eq!(types, expected);
        assert_eq!(types.len(), 2);
        assert!(SCALARS.get() > 0, "{src}");
    }
}

#[test]
fn lists_and_interpolations_stay_out_of_fixed_scalar_checks() {
    let lib = Prelude::standard().unwrap();
    for src in [
        r#"my f x = builtin::str_split x "."
our first = f "a.b"
our second = f "none""#,
        r#"my f x = builtin::str_trim " %{x} "
our first = f "a"
our second = f "b""#,
    ] {
        let (_, expected) = lib.inspect_at(src.into(), None).unwrap();
        SCALARS.set(0);
        let (_, types) = lib.check_at(src.into(), None, true).unwrap();
        assert_eq!(types, expected);
        assert_eq!(SCALARS.get(), 0, "{src}");
    }
}
