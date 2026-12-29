#![cfg(feature = "syntax")]
use yu_core::{
    effect::nominal::syntax::Prelude,
    fatal::Exit,
    recursive::branch::{Outcome, Value},
};

#[test]
fn playground_islands_use_the_same_recursive_entry_as_inline_arms() {
    let lib = Prelude::standard().unwrap();
    let src = include_str!("../../../web/playground/examples/yulang2-ordinary-islands.yu");
    let exe = lib.compile_script(src.into()).unwrap();
    assert_eq!(
        exe.run(&mut Vec::new(), 32).unwrap(),
        ["7", "true", "\"ok\"", "8"]
    );
    let id = include_str!("../../../web/playground/examples/yulang2-identity-island.yu");
    assert_eq!(
        lib.compile_script(id.into())
            .unwrap()
            .run(&mut Vec::new(), 32)
            .unwrap(),
        ["7", "true", "\"ok\""]
    );
}

#[test]
fn escaped_closure_preserves_local_identity() {
    let src = include_str!("../../../web/playground/examples/polymorphic-escaping-closure.yu");
    let src = format!("{src}\nint_result\nbool_result\nstring_result\nmain");
    let exe = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    assert_eq!(
        exe.run(&mut Vec::new(), 32).unwrap(),
        ["7", "true", "\"ok\"", "7"]
    );
}

#[test]
fn block_shape_does_not_change_recursion_or_logical_depth() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "my f n = if n == 0 { 7 } else { f (n - 1) }\nf 2000",
        "my f n = if n == 0:\n    7\nelse:\n    f (n - 1)\nf 2000",
        "case 'c 2000: 0 -> { 7 }, n -> { 'c.again (n - 1) }",
        "case 'c 2000:\n    0 ->\n        7\n    n ->\n        'c.again (n - 1)",
    ] {
        let p = lib
            .compile_program(src.into())
            .unwrap()
            .into_image()
            .link()
            .unwrap();
        assert_eq!(
            p.run(0, Value::Bit(false), 20),
            Some(Exit::Return(Outcome::Timeout))
        );
        assert_eq!(
            p.run(0, Value::Bit(false), 2010),
            Some(Exit::Return(Outcome::Value(Value::Num(7.into()))))
        );
        let script = lib.compile_script(src.into()).unwrap();
        assert_eq!(script.run(&mut Vec::new(), 2010).unwrap(), ["7"]);
    }
}

#[test]
fn statement_blocks_keep_prior_effects() {
    let lib = Prelude::standard().unwrap();
    let src = "my pick n = if n == 0 { say 7; 9 } else { n }\npick 0";
    assert!(lib.compile_program(src.into()).is_err());
    let mut out = Vec::new();
    assert_eq!(
        lib.compile_script(src.into())
            .unwrap()
            .run(&mut out, 16)
            .unwrap(),
        ["9"]
    );
    assert_eq!(out, b"7\n");
}

#[test]
fn semicolons_keep_locals_in_the_indented_continuation() {
    let lib = Prelude::standard().unwrap();
    for separator in ["; ", ";\n        ", "\n        "] {
        let source = format!(
            "my threads n =\n    my lines = nondet::list:\n        my x = std::int::div(10000 * each 1..<n, n){separator}my y = 10000 - x\n        each [(x, y), (y, x)]\n    lines\nsay:threads 3"
        );
        let mut out = Vec::new();
        lib.compile_script(source.into())
            .unwrap()
            .run(&mut out, 256)
            .unwrap();
        assert_eq!(
            out,
            b"[(3333, 6667), (6667, 3333), (6666, 3334), (3334, 6666)]\n"
        );
    }
    let source = "my f x =\n    my a = x; my b = a;\n    b;\nmy a = 3\nf 7\na";
    assert_eq!(
        lib.compile_script(source.into())
            .unwrap()
            .run(&mut Vec::new(), 16)
            .unwrap(),
        ["7", "3"]
    );
}

#[test]
fn branch_bindings_do_not_overwrite_the_enclosing_call_scope() {
    let src = r#"my offset = 10
my choose x =
    my local = offset + x
    my value = if x > 0:
        my local = local + 1
        local
    else { my local = local - 1; local }
    (value, local)
choose 4
choose (-1)
offset"#;
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 32).unwrap(),
        ["(15, 14)", "(8, 9)", "10"]
    );
}

#[test]
fn nested_if_and_boolean_case_keep_the_input_scope() {
    let src = r#"my choose b x =
    my local = x + 1
    my offset = if b: (if local > 0: local + 10 else: local - 10) else: local
    my result = case b: true -> { my local = offset + 1; local }, false -> local + 2
    (result, local)
choose true 4
choose true (-3)
choose false 4"#;
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 32).unwrap(),
        ["(16, 5)", "(-11, -2)", "(7, 5)"]
    );
}

#[test]
fn guarded_payload_bindings_are_private_to_each_arm() {
    let src = r#"my choose x =
    my a = x + 10
    my out = case just x:
        just a if a > 0 -> { my a = a + 1; a }
        just z -> a - z
        nil -> a
    (out, a)
choose 4
choose (-3)"#;
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 32).unwrap(),
        ["(5, 14)", "(10, 7)"]
    );
}

#[test]
fn return_in_a_strict_product_joins_only_the_escape_value() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "(return 7, {say 88; 9})",
        "{first: return 7, second: {say 88; 9}}",
        "[return 7, {say 88; 9}]",
    ] {
        let source = format!("pub sample() = sub:\n    say 1\n    {body}\nsample()");
        let (script, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(types, [("sample".into(), Some("() -> [out] int".into()))]);
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 128).unwrap(), ["7"]);
        assert_eq!(out, b"1\n");
    }
}

#[test]
fn strict_product_keeps_shapes_and_checks_dormant_elements() {
    let lib = Prelude::standard().unwrap();
    for (source, expected) in [
        (
            "pub sample() = sub:\n    (sub: return 7, 9)\nsample()",
            "(7, 9)",
        ),
        (
            "pub sample(flag:bool) = sub:\n    ((if flag: return (7,9) else: 5), 2)\n(sample true, sample false)",
            "((7, 9), (5, 2))",
        ),
        (
            "struct point {x:int}\npub sample() = sub:\n    my r = {x:return 7,}\n    my p = point r\n    42\nsample()",
            "7",
        ),
    ] {
        let script = lib.compile_script(source.into()).unwrap();
        assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), [expected]);
    }
    for source in [
        "pub sample() = sub:\n    (return 7, true + 2)\nsample()",
        "struct point {x:int}\npub sample() = sub:\n    my r = {y:return 7,}\n    my p = point r\n    42\nsample()",
    ] {
        let got = lib
            .compile_script(source.into())
            .err()
            .expect("ill-typed expression accepted");
        assert_eq!(
            got.cause,
            yu_core::effect::nominal::syntax::Cause::InconsistentTypes
        );
    }
}

#[test]
fn forward_choices_before_return_preserve_both_paths() {
    let lib = Prelude::standard().unwrap();
    let source = r#"pub pick(flag:bool) = sub:
    my a = if flag:
        say 11
        1
    else:
        say 22
        5
    (return a, {say 99; 9})
(pick true, pick false)"#;
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(types, [("pick".into(), Some("bool -> [out] int".into()))]);
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["(1, 5)"]);
    assert_eq!(out, b"11\n22\n");

    let invalid = source.replace("{say 99; 9}", "true + 2");
    let got = lib
        .compile_script(invalid.into())
        .err()
        .expect("ill-typed expression accepted");
    assert_eq!(
        got.cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    );
}

#[test]
fn exhaustive_choices_in_products_return_to_the_same_sub() {
    let lib = Prelude::standard().unwrap();
    for product in [
        "((if flag: return 1 else: return 5), {say 99; 9})",
        "{first: (if flag: return 1 else: return 5), second: {say 99; 9}}",
        "[(if flag: return 1 else: return 5), {say 99; 9}]",
    ] {
        let source = format!(
            "pub pick(flag:bool) = sub:\n    say 8\n    {product}\n(pick true, pick false)"
        );
        let (script, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(types, [("pick".into(), Some("bool -> [out] int".into()))]);
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 128).unwrap(), ["(1, 5)"]);
        assert_eq!(out, b"8\n8\n");
    }
    for (source, result) in [
        (
            "pub picks(x:int) = sub:\n    ((if x < 0: return 1 elsif x == 0: return 5 else: return 9), 9)\n(picks (-1), picks 0, picks 1)",
            "(1, 5, 9)",
        ),
        (
            "pub leaves(flag:bool) = sub:\n    ((if flag: return (7,9) else: (sub: return 5)), 2)\n(leaves true, leaves false)",
            "((7, 9), (5, 2))",
        ),
    ] {
        let script = lib.compile_script(source.into()).unwrap();
        assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), [result]);
    }
    let invalid =
        "pub pick(flag:bool) = sub:\n    ((if flag: return 1 else: return 5), true + 2)\npick true";
    let got = lib
        .compile_script(invalid.into())
        .err()
        .expect("ill-typed dormant expression accepted");
    assert_eq!(
        got.cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    );
}

#[test]
fn scalar_case_returns_from_each_arm_inside_strict_products() {
    let lib = Prelude::standard().unwrap();
    let case = "(case n: 0 -> return 1, 1 -> return 2, _ -> return 5)";
    for product in [
        format!("({case}, {{say 99; 9}})"),
        format!("{{first: {case}, second: {{say 99; 9}}}}"),
        format!("[{case}, {{say 99; 9}}]"),
    ] {
        let source =
            format!("pub pick(n:int) = sub:\n    say 8\n    {product}\n(pick 0, pick 1, pick 2)");
        let (script, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(types, [("pick".into(), Some("int -> [out] int".into()))]);
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 128).unwrap(), ["(1, 2, 5)"]);
        assert_eq!(out, b"8\n8\n8\n");
    }
    let guarded = "pub pick(n:int) = sub:\n    ((case n: x if ({say x; x<0}) -> return 1, 0 -> return 2, y -> return y), 9)\n(pick (-1), pick 0, pick 5)";
    let script = lib.compile_script(guarded.into()).unwrap();
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["(1, 2, 5)"]);
    assert_eq!(out, b"-1\n0\n5\n");

    let mixed =
        "pub pick(n:int) = sub:\n    ((case n: 0 -> return (1,9), _ -> 5), 9)\n(pick 0, pick 2)";
    let script = lib.compile_script(mixed.into()).unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["((1, 9), (5, 9))"]
    );

    let uncovered =
        "pub pick(n:int) = sub:\n    ((case n: 0 -> return 1, x if x < 0 -> return 5), 9)\npick 0";
    let got = lib
        .compile_script(uncovered.into())
        .err()
        .expect("guarded final binder incorrectly covers the case");
    assert_eq!(
        got.cause,
        yu_core::effect::nominal::syntax::Cause::NonExhaustiveCase
    );
    let invalid = format!("pub pick(n:int) = sub:\n    ({case}, true+2)\npick 0");
    let got = lib
        .compile_script(invalid.into())
        .err()
        .expect("ill-typed dormant expression accepted");
    assert_eq!(
        got.cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    );
}

#[test]
fn tuple_case_returns_from_each_arm_inside_strict_products() {
    let lib = Prelude::standard().unwrap();
    let decision = "(case (n,0): (0,_) -> return 1, _ -> return 5)";
    for product in [
        format!("({decision}, {{say 99; 9}})"),
        format!("{{first: {decision}, second: {{say 99; 9}}}}"),
        format!("[{decision}, {{say 99; 9}}]"),
    ] {
        let source = format!("pub pick(n:int) = sub:\n    say 8\n    {product}\n(pick 0, pick 2)");
        let (script, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(types, [("pick".into(), Some("int -> [out] int".into()))]);
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 128).unwrap(), ["(1, 5)"]);
        assert_eq!(out, b"8\n8\n");
    }

    let guarded = "pub pick(n:int) = sub:\n    ((case (n,0): (x,_) if ({say x; x<0}) -> return 1, (0,_) -> return 2, _ -> return 5), 9)\n(pick (-1), pick 0, pick 5)";
    let script = lib.compile_script(guarded.into()).unwrap();
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["(1, 2, 5)"]);
    assert_eq!(out, b"-1\n0\n5\n");

    let whole = "pub pick(n:int) = sub:\n    ((case (n,0): (0,_) -> return (1,9), args -> return args), (5,9))\n(pick 0, pick 2)";
    let script = lib.compile_script(whole.into()).unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["((1, 9), (2, 0))"]
    );

    let mixed = "pub pick(n:int) = sub:\n    ((case (n,0): (0,_) -> return (1,9), _ -> 5), 9)\n(pick 0, pick 2)";
    let script = lib.compile_script(mixed.into()).unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["((1, 9), (5, 9))"]
    );

    let uncovered = "pub pick(n:int) = sub:\n    ((case (n,0): (0,_) -> return 1, x if false -> return 5), 9)\npick 0";
    let got = lib
        .compile_script(uncovered.into())
        .err()
        .expect("nonexhaustive case accepted");
    assert_eq!(
        got.cause,
        yu_core::effect::nominal::syntax::Cause::NonExhaustiveCase
    );
    let invalid = format!("pub pick(n:int) = sub:\n    ({decision}, true+2)\npick 0");
    let got = lib
        .compile_script(invalid.into())
        .err()
        .expect("ill-typed dormant element accepted");
    assert_eq!(
        got.cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    );
}

#[test]
fn return_literal_list_from_strict_product() {
    let lib = Prelude::standard().unwrap();
    for literal in ["[]", "[1]", "[1, 2]", "[1.0, 2.0]"] {
        let script = lib
            .compile_script(
                format!("sub:\n    say 8\n    (return {literal}, {{say 99; 9}})").into(),
            )
            .unwrap();
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 128).unwrap(), [literal]);
        assert_eq!(out, b"8\n");
    }
    let source = "pub pick(xs:list int) = sub:\n    ((case xs: [] -> return [1], ys -> return ys), {say 99; 9})\n(pick [], pick [4])";
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [("pick".into(), Some("list int -> [out] list int".into()))]
    );
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["([1], [4])"]);
    assert!(out.is_empty());
}

#[test]
fn nested_array_returns_keep_row_boundaries_and_skip_the_rest_of_a_product() {
    let lib = Prelude::standard().unwrap();
    for (body, value) in [
        ("(return ([[n]]), {say 99; 9})", "([[0]], [[2]])"),
        (
            "my rows = [[n]]\n    (return rows, {say 99; 9})",
            "([[0]], [[2]])",
        ),
        (
            "(return ([[n], [7, 8]]), {say 99; 9})",
            "([[0], [7, 8]], [[2], [7, 8]])",
        ),
        (
            "(return ([[7, 8], [n], [9]]), {say 99; 9})",
            "([[7, 8], [0], [9]], [[7, 8], [2], [9]])",
        ),
        (
            "((if n == 0: return ([[n], [7]]) else: return ([[8]])), {say 99; 9})",
            "([[0], [7]], [[8]])",
        ),
    ] {
        let source = format!("pub pick(n:int) = sub:\n    {body}\n(pick 0, pick 2)");
        let (script, types) = lib
            .inspect_script(source.clone().into())
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        assert_eq!(
            types,
            [("pick".into(), Some("int -> [out] array (array int)".into()))]
        );
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 256).unwrap(), [value]);
        assert!(out.is_empty());
    }
    let bad = "pub pick(n:int) = sub:\n    (return ([[n]]), true+2)\npick 2";
    assert_eq!(
        lib.compile_script(bad.into())
            .err()
            .expect("ill-typed dormant element accepted")
            .cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    );
}

#[test]
fn return_a_selected_array_from_a_strict_product() {
    let lib = Prelude::standard().unwrap();
    let (src, plain) = (
        "pub pick(n:int) = sub:\n    (return (if n == 0: [1] else: [2, 3]), {say 99; 9})\n(pick 0, pick 2)",
        "pub pick(n:int) = sub:\n    return (if n == 0: [1] else: [2, 3])\n(pick 0, pick 2)",
    );
    for (source, expected_type) in [(src, "int -> [out] array int"), (plain, "int -> array int")] {
        let (script, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(types, [("pick".into(), Some(expected_type.into()))]);
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 256).unwrap(), ["([1], [2, 3])"]);
        assert!(out.is_empty());
    }

    let effectful = src.replace(
        "n == 0: [1] else: [2, 3]",
        "n == 0: ({say 10; [1]}) else: ({say 20; [2, 3]})",
    );
    let script = lib.compile_script(effectful.into()).unwrap();
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 256).unwrap(), ["([1], [2, 3])"]);
    assert_eq!(out, b"10\n20\n");

    let bad = src.replace("{say 99; 9}", "true+2");
    assert_eq!(
        lib.compile_script(bad.into())
            .err()
            .expect("ill-typed dormant element accepted")
            .cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes,
    );
}

#[test]
fn return_existing_list_from_strict_product() {
    let prelude = Prelude::standard().unwrap();
    let source = "pub pick(xs:list int) = sub:\n    say 8\n    (return xs, {say 99; 9})\nmy flag = 2 < 1\nmy xs = if flag: [] else: [4]\n(pick xs, pick [])";
    let (script, types) = prelude.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [("pick".into(), Some("list int -> [out] list int".into()))]
    );
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["([4], [])"]);
    assert_eq!(out, b"8\n8\n");
    let invalid = "pub pick(xs:list int) = sub:\n    (return xs, true+2)\npick [4]";
    let error = prelude
        .compile_script(invalid.into())
        .err()
        .expect("ill-typed dormant element accepted");
    assert_eq!(
        error.cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    );
}

#[test]
fn closed_record_case_returns_inside_strict_products() {
    let lib = Prelude::standard().unwrap();
    let decision = "(case {x: n, y: 0}: {x: 0, y: _} -> return 1, _ -> return 5)";
    for product in [
        format!("({decision}, {{say 99; 9}})"),
        format!("{{first: {decision}, second: {{say 99; 9}}}}"),
        format!("[{decision}, {{say 99; 9}}]"),
    ] {
        let source = format!("pub pick(n:int) = sub:\n    say 8\n    {product}\n(pick 0, pick 2)");
        let (script, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(types, [("pick".into(), Some("int -> [out] int".into()))]);
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 128).unwrap(), ["(1, 5)"]);
        assert_eq!(out, b"8\n8\n");
    }
    let guarded = "pub pick(n:int) = sub:\n    ((case {x: n, y: 0}: {x: x, y: _} if ({say x; x<0}) -> return 1, {x: 0, y: _} -> return 2, _ -> return 5), {say 99; 9})\n(pick (-1), pick 0, pick 5)";
    let script = lib.compile_script(guarded.into()).unwrap();
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["(1, 2, 5)"]);
    assert_eq!(out, b"-1\n0\n5\n");

    let whole = "pub pick(n:int) = sub:\n    ((case {x: n, y: 0}: {x: 0, y: _} -> return 1, args -> return args.x), 9)\n(pick 0, pick 2)";
    let script = lib.compile_script(whole.into()).unwrap();
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["(1, 2)"]);
    let mixed = "pub pick(n:int) = sub:\n    ((case {x: n, y: 0}: {x: 0, y: _} -> return (1, 2), args -> args.x), 9)\n(pick 0, pick 2)";
    let script = lib.compile_script(mixed.into()).unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["((1, 2), (2, 9))"]
    );
    let invalid = format!("pub pick(n:int) = sub:\n    ({decision}, true+2)\npick 0");
    let got = lib
        .compile_script(invalid.into())
        .err()
        .expect("ill-typed dormant element accepted");
    assert_eq!(
        got.cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    );
}

#[test]
fn list_case_returns_from_each_arm_inside_strict_products() {
    let lib = Prelude::standard().unwrap();
    let decision = "(case xs: [] -> return 1, _ -> return 5)";
    for product in [
        format!("({decision}, {{say 99; 9}})"),
        format!("{{first: {decision}, second: {{say 99; 9}}}}"),
        format!("[{decision}, {{say 99; 9}}]"),
    ] {
        let source =
            format!("pub pick(xs:list int) = sub:\n    say 8\n    {product}\n(pick [], pick [4])");
        let (script, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(
            types,
            [("pick".into(), Some("list int -> [out] int".into()))]
        );
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 128).unwrap(), ["(1, 5)"]);
        assert_eq!(out, b"8\n8\n");
    }

    let guarded = "pub pick(xs:list int) = sub:\n    ((case xs: [] if ({say 9; false}) -> return 1, [] -> return 2, _ -> return 5), 9)\n(pick [], pick [4])";
    let script = lib.compile_script(guarded.into()).unwrap();
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["(2, 5)"]);
    assert_eq!(out, b"9\n");

    let whole = "pub pick(xs:list int) = sub:\n    ((case xs: [] -> return 1, ys -> return (builtin::length ys)), 9)\n(pick [], pick [4,5])";
    let script = lib.compile_script(whole.into()).unwrap();
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["(1, 2)"]);

    let mixed = "pub pick(xs:list int) = sub:\n    ((case xs: [] -> return (1,9), _ -> 5), 9)\n(pick [], pick [4])";
    let script = lib.compile_script(mixed.into()).unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["((1, 9), (5, 9))"]
    );

    for (source, cause) in [
        (
            "pub pick(xs:list int) = sub:\n    ((case xs: [] -> return 1, ys if false -> return 5), 9)\npick []".into(),
            yu_core::effect::nominal::syntax::Cause::NonExhaustiveCase,
        ),
        (
            format!("pub pick(xs:list int) = sub:\n    ({decision}, true+2)\npick []"),
            yu_core::effect::nominal::syntax::Cause::InconsistentTypes,
        ),
    ] {
        let got = lib.compile_script(source.into()).err().expect("invalid case accepted");
        assert_eq!(got.cause, cause);
    }
}

#[test]
fn guarded_boolean_case_returns_from_each_arm_inside_strict_products() {
    let lib = Prelude::standard().unwrap();
    let decision =
        "(case b: true if ({say 8; false}) -> return 3, true -> return 1, false -> return 5)";
    for product in [
        format!("({decision}, {{say 99; 9}})"),
        format!("{{first: {decision}, second: {{say 99; 9}}}}"),
        format!("[{decision}, {{say 99; 9}}]"),
    ] {
        let source = format!("pub pick(b:bool) = sub:\n    {product}\n(pick true, pick false)");
        let (script, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(types, [("pick".into(), Some("bool -> [out] int".into()))]);
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 128).unwrap(), ["(1, 5)"]);
        assert_eq!(out, b"8\n");
    }

    let reverse = "pub pick(b:bool) = sub:\n    ((case b: false if ({say 8; true}) -> return 3, false -> return 1, true -> return 5), 9)\n(pick true, pick false)";
    let script = lib.compile_script(reverse.into()).unwrap();
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["(5, 3)"]);
    assert_eq!(out, b"8\n");

    let mixed = "pub pick(b:bool) = sub:\n    ((case b: true if false -> return (3,9), true -> return (1,9), false -> 5), 9)\n(pick true, pick false)";
    let script = lib.compile_script(mixed.into()).unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["((1, 9), (5, 9))"]
    );

    for (source, cause) in [
        (
            "pub pick(b:bool) = sub:\n    ((case b: true if false -> return 3, false -> return 5), 9)\npick true".into(),
            yu_core::effect::nominal::syntax::Cause::NonExhaustiveCase,
        ),
        (
            format!("pub pick(b:bool) = sub:\n    ({decision}, true+2)\npick true"),
            yu_core::effect::nominal::syntax::Cause::InconsistentTypes,
        ),
    ] {
        let got = lib.compile_script(source.into()).err().expect("invalid case accepted");
        assert_eq!(got.cause, cause);
    }
}

#[test]
fn record_binding_after_an_escape_has_no_absent_fields() {
    let lib = Prelude::standard().unwrap();
    let src = include_str!("fixtures/record-binding-escape.yu");
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(types, [("sample".into(), Some("() -> [out] int".into()))]);
    let mut out = Vec::new();
    script.run(&mut out, 128).unwrap();
    assert_eq!(out, b"3\n7\n13\n17\n19\n23\n29\n(31, 37)\n(31, 37)\n");
    for bad in [
        "say: sub {my {x}={y:2,}; x}",
        "say: sub {my {x}=2; x}",
        "say: sub {my {x=unknown}=return 7; 9}",
        "say: sub {my {x=true+1}=return 7; 9}",
        "say: sub {my {x}=return 7; true+1}",
        "say: sub {my {x:a,y:a}=return 7; 9}",
        "our bad() = sub {my {x=unknown}=return 7;0}\nsay 3",
        "our bad() = sub {my {x={my z:int=false; z}}=return 7;0}\nsay 3",
        "our bad() = sub {my {x}=return 7; my z:int=false; z}\nsay 3",
    ] {
        assert!(lib.compile_script(bad.into()).is_err(), "{bad}");
    }
}

#[test]
fn an_inline_if_arm_can_start_with_a_block_or_a_record() {
    let src = "say: if true: {say 1; 2} else: 0
say: if false: {say 9; 0} elsif true: {say 3; 4} else: {say 9; 0}
say: if false: 0 else: {say 5; 6}
my pick b = if b: {x:7, y:8} else: {x:9, y:10}
((pick true).x,(pick false).y)";
    let lib = Prelude::standard().unwrap();
    let exe = lib.compile_script(src.into()).unwrap();
    let mut output = Vec::new();
    assert_eq!(
        exe.run(&mut output, 32).unwrap(),
        ["()", "()", "()", "(7, 10)"]
    );
    assert_eq!(output, b"1\n2\n3\n4\n5\n6\n");
}
