//! §§2.1, 4.2, 7.1. The same declaration schemes feed inspection
//! and subsequent uses, including initializers in companion modules.
use super::*;

#[test]
fn a_value_and_a_function_result_keep_the_same_nominal_head() {
    let src = "struct point { x:int, y:int }
mod point:
    pub origin = point {x:0,y:0}
our origin = point::origin
our read () = origin";
    check(
        src,
        &[
            ("point::origin", "point"),
            ("origin", "point"),
            ("read", "() -> point"),
        ],
    );
    check(
        "struct wrap 'a {x:'a}
our w = wrap {x:42}
our read () = w",
        &[("w", "wrap int"), ("read", "() -> wrap int")],
    );
}

#[test]
fn declarations_publish_the_checked_binding_before_specialization() {
    let src = "our n = 3
our use_n () = n
my n = true
our second () = n
our wider:float = 3
our both = if true: 1 else: false
our read () = both
our (x,y) = (wider,n)";
    check(
        src,
        &[
            ("n", "int"),
            ("use_n", "() -> int"),
            ("second", "() -> bool"),
            ("wider", "float"),
            ("both", "int | bool"),
            ("read", "() -> int | bool"),
            ("x", "float"),
            ("y", "bool"),
        ],
    );
}

#[test]
fn declared_cast_at_a_value_boundary_keeps_source_and_target_distinct() {
    check(
        "struct user_id { raw: int }
cast(x: user_id): int = x.raw
cast(x: int): user_id = user_id { raw: x }
our id: user_id = 7
our raw: int = id
our read () = id
",
        &[("id", "user_id"), ("raw", "int"), ("read", "() -> user_id")],
    );
}

#[test]
fn shared_centers_reach_aliases_and_already_checked_consumers() {
    check(
        "our z = [1]
our w = z
our first () = z[0]
my f:list float = w",
        &[
            ("z", "array float"),
            ("w", "array float"),
            ("first", "() -> float"),
        ],
    );
    check(
        "our a = []
our b = a
our n:list int = b
our t:list str = b",
        &[
            ("a", "array 'a"),
            ("b", "array 'a"),
            ("n", "list int"),
            ("t", "list str"),
        ],
    );
    let p = Prelude::standard().unwrap();
    for src in [
        "our z = [1]\nour w = z\nour i:list int = z\nour j:list float = w",
        "our ls () = []\nour w = ls ()\nour i:list int = w\nour j:list str = w",
        "struct user_id { raw: int }\nour n:user_id = 7",
    ] {
        assert!(p.inspect_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn lambda_schemes_feed_both_the_public_record_and_calls() {
    check(
        r#"our f = \x -> x
our flag = f true
our n = f 3
our r = {x:4,y:f}"#,
        &[
            ("f", "'a -> 'a"),
            ("flag", "bool"),
            ("n", "int"),
            ("r", "{x: int, y: 'a -> 'a}"),
        ],
    );
}

#[test]
fn even_an_unused_cast_must_have_the_declared_result_and_an_empty_row() {
    let prelude = Prelude::standard().unwrap();
    let prefix = "struct user_id { raw:int }
act ask:
    our get: () -> int
cast(x:user_id): int = ";
    for body in ["true", "ask::get()"] {
        let error = prelude
            .inspect_script(format!("{prefix}{body}").into())
            .err()
            .unwrap();
        assert_eq!(error.cause, Cause::InconsistentTypes);
    }
    assert!(
        prelude
            .inspect_script(format!("{prefix}catch ask::get(): ask::get(), k -> 42").into())
            .is_ok()
    );
}

#[test]
fn struct_methods_use_the_receivers_declared_columns() {
    check(
        r#"struct point {x:int,y:int} with:
    our p.norm2 = p.x * p.x + p.y * p.y
struct wrap 'a {x:'a} with:
    our p.value = p.x
our distance () = point {x:3,y:4} .norm2
our take x = (wrap {x:x,}).value
our n () = take 1
our s () = take "hi""#,
        &[
            ("distance", "() -> int"),
            ("take", "'a -> 'a"),
            ("n", "() -> int"),
            ("s", "() -> str"),
        ],
    );
}

#[test]
fn a_selected_method_closes_a_recursive_component_and_propagates_its_effects() {
    check(
        "act ask:
    our get: () -> int
struct point {x:int} with:
    our p.choose n = if n == 0: p.x + ask::get() else: visit (n-1)
our visit (n:int) = (point {x:42,}).choose n",
        &[("visit", "int -> [ask] int")],
    );
}

#[test]
fn declared_bottom_result_checks_even_unused_bodies() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "7",
        "true",
        "()",
        "(1, 2)",
        "{x: 7,}",
        "[7]",
        "if true: builtin::abort \"stop\" else: 3",
        "case true: true -> builtin::abort \"stop\", false -> 3",
    ] {
        for tail in ["say 3", "f()"] {
            let src = format!("pub f(): never = {body}\n{tail}");
            assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
            assert!(lib.inspect_script(src.clone().into()).is_err(), "{src}");
        }
    }

    for (header, expected) in [
        ("pub f(): never = builtin::abort \"stop\"", "() -> never"),
        ("pub f() = builtin::abort \"stop\"", "() -> never"),
        (
            "pub f(): never = if true: builtin::abort \"a\" else: builtin::abort \"b\"",
            "() -> never",
        ),
        (
            "pub f(): never = {say 1; builtin::abort \"stop\"}",
            "() -> [out] never",
        ),
        (
            "pub f() = {say 1; builtin::abort \"stop\"}",
            "() -> [out] never",
        ),
    ] {
        let src = format!("{header}\nsay 3");
        check(&src, &[("f", expected)]);
        let mut output = Vec::new();
        compile(&src).run(&mut output, 100).unwrap();
        assert_eq!(output, b"3\n", "{src}");
    }
}

#[test]
fn declared_bottom_result_preserves_never_name_resolution() {
    for (src, wanted) in [
        (
            "enum never = only\npub f(): never = never::only\nsay: f()",
            "only\n",
        ),
        ("type never = int\npub f(): never = 7\nsay: f()", "7\n"),
        (
            "struct never {x:int}\npub f(): never = never {x:7}\nsay: f().x",
            "7\n",
        ),
        (
            "mod m:\n    struct never {x:int}\n    pub f(): never = never {x:7}\nsay: m::f().x",
            "7\n",
        ),
        // An explicitly empty input domain is not part of the scalar
        // result correction. In particular, returning that input is valid.
        ("pub f(x: never): never = x\nsay 3", "3\n"),
    ] {
        let mut output = Vec::new();
        compile(src).run(&mut output, 100).unwrap();
        assert_eq!(output, wanted.as_bytes(), "{src}");
    }
}

#[test]
fn a_returned_lambda_is_not_a_bottom_value() {
    let lib = Prelude::standard().unwrap();
    for body in [
        r#"\x -> builtin::abort "stop""#,
        r#"\x -> x"#,
        r#"{my g = \x -> builtin::abort "stop"; g}"#,
        r#"{my g = \x -> 7; my h = g; h}"#,
        r#"{my n = 7; my g = \x -> n; g}"#,
        r#"if true: builtin::abort "stop" else: (\x -> 7)"#,
    ] {
        let src = format!("pub f(): never = {body}\nsay 3");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
        assert!(lib.inspect_script(src.clone().into()).is_err(), "{src}");
    }

    // Construction is a pure value, whereas invoking it has its own row
    // and result. Do not transfer the producer to the invocation's result.
    for (header, expected) in [
        (
            r#"pub f() = \x -> builtin::abort "stop""#,
            "() -> any -> never",
        ),
        (
            r#"pub f(): never = (\x -> builtin::abort "stop") 1"#,
            "() -> never",
        ),
        (
            r#"pub f(): never = {my g = \x -> builtin::abort "stop"; my h = g; h 1}"#,
            "() -> never",
        ),
        (
            r#"pub f(): [out] never = {say 1; builtin::abort "stop"}"#,
            "() -> [out] never",
        ),
        (
            r#"pub f(): never = {my g = \x -> 7; builtin::abort "stop"}"#,
            "() -> never",
        ),
    ] {
        let src = format!("{header}\nsay 3");
        check(&src, &[("f", expected)]);
        let mut output = Vec::new();
        compile(&src).run(&mut output, 100).unwrap();
        assert_eq!(output, b"3\n", "{src}");
    }
}

#[test]
fn written_scalar_results_reject_actual_lambda_values() {
    let lib = Prelude::standard().unwrap();
    for (prefix, annotation, required) in [
        ("", "int", "int"),
        ("", "bool", "bool"),
        ("", "str", "str"),
        ("", "unit", "()"),
        ("", "()", "()"),
        ("type number = int\n", "number", "int"),
    ] {
        for body in [
            r#"\x -> x"#,
            r#"\x -> builtin::abort "stop""#,
            r#"{my g = \x -> x; g}"#,
            r#"{my g = \x -> x; my h = g; h}"#,
            r#"{my n = 7; my g = \x -> n; g}"#,
            r#"if true: builtin::abort "stop" else: (\x -> x)"#,
        ] {
            let src = format!("{prefix}pub f(): {annotation} = {body}\nsay 3");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            let shape = err.shape.as_ref().expect(&src);
            assert_eq!(shape.actual, "function", "{src}");
            assert_eq!(shape.required, required, "{src}");
            assert!(lib.inspect_script(src.clone().into()).is_err(), "{src}");
        }
    }
    // A concrete scalar on one branch cannot hide a lambda on the
    // other, even if that branch is not selected in this execution.
    let src = "pub f(): int = if true: 7 else: (\\x -> x)\nsay 3";
    assert!(lib.compile_script(src.into()).is_err());
    assert!(lib.inspect_script(src.into()).is_err());
}

#[test]
fn scalar_result_checks_preserve_lambda_application_and_context() {
    for (src, wanted) in [
        (
            r#"pub f(): int = {my g = \x -> x; g 7}
say: f()"#,
            "7\n",
        ),
        (
            r#"pub f(): bool = {my g = \x -> x; true}
say: f()"#,
            "true\n",
        ),
        (
            r#"pub f(): str = (\x -> "ok") 1
say: f()"#,
            "ok\n",
        ),
        (
            r#"pub f(): unit = (\x -> ()) 1
say: f()"#,
            "()\n",
        ),
        (
            r#"pub f(): int = (\x -> builtin::abort "stop") 1
say 3"#,
            "3\n",
        ),
        (
            r#"pub f(): _ = \x -> x
say: (f()) 7"#,
            "7\n",
        ),
        (
            r#"pub f(x: 'a): 'a = x
say: (f(\x -> x)) 7"#,
            "7\n",
        ),
        (
            r#"pub f(x: int -> int): int = x 4
say: f(\y -> y)"#,
            "4\n",
        ),
        (
            r#"pub f(): any = \x -> x
say 3"#,
            "3\n",
        ),
        (
            r#"pub f(): (int -> int) = \x -> x
say 3"#,
            "3\n",
        ),
        (
            r#"pub f() = if true: 7 else: (\x -> x)
say 3"#,
            "3\n",
        ),
        ("type number = int\npub f(): number = 7\nsay: f()", "7\n"),
        (
            "enum str = some\npub f(): str = str::some\nsay: f()",
            "some\n",
        ),
        (
            "cast(x:bool): int = 7\npub f(): int = true\nsay: f()",
            "7\n",
        ),
    ] {
        let mut output = Vec::new();
        compile(src).run(&mut output, 100).unwrap();
        assert_eq!(output, wanted.as_bytes(), "{src}");
    }
}

#[test]
fn a_scalar_result_mismatch_reports_the_written_cap() {
    let src = r#"pub f(): int = \x -> x
say 3"#;
    let lib = Prelude::standard().unwrap();
    let err = lib.compile_script(src.into()).err().expect(src);
    let origins = err.origins.expect(src);
    assert_eq!(origins.expected.ty, "int");
    assert_eq!(origins.actual.ty, "function");
    assert_eq!(&src[origins.expected.range], "int");
    assert_eq!(&src[origins.actual.range], r#"\x -> x"#);
}

#[test]
fn written_scalar_results_reject_known_unsaturated_functions() {
    let lib = Prelude::standard().unwrap();
    for (prefix, body) in [
        ("pub keep x y = y\n", "keep"),
        ("pub keep x y = y\n", "keep 1"),
        ("pub keep x y = y\n", "{my p = keep; p}"),
        ("", "{my keep x y = y; keep}"),
    ] {
        for (annotation, required) in [("int", "int"), ("never", "never")] {
            let src = format!("{prefix}pub f(): {annotation} = {body}\nsay 3");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            let shape = err.shape.as_ref().expect(&src);
            assert_eq!(shape.actual, "function", "{src}");
            assert_eq!(shape.required, required, "{src}");
            assert!(lib.inspect_script(src.clone().into()).is_err(), "{src}");
        }
    }
}

#[test]
fn written_scalar_results_accept_saturated_known_functions() {
    for src in [
        "pub keep x y = y\npub f(): int = keep 1 3\nsay: f()",
        "pub keep x y = y\npub f(): int = {my p = keep 1; p 3}\nsay: f()",
        "pub f(): int = {my keep x y = y; keep 1 3}\nsay: f()",
        r#"pub f(): int = {my keep = \x y -> y; keep 1 3}
say: f()"#,
        "pub keep x y = y\npub f(): any = keep 1\nsay 3",
        r#"pub keep x y = y
pub f(): int = keep (builtin::abort "stop")
say 3"#,
        "pub keep x y = y\npub f() = keep 1\nsay: f() 3",
    ] {
        let mut out = Vec::new();
        compile(src).run(&mut out, 100).unwrap();
        assert_eq!(out, b"3\n", "{src}");
    }
}

#[test]
fn written_scalar_results_preserve_eager_nonreturning_arguments() {
    for annotation in ["int", "never"] {
        for (prefix, body) in [
            ("", r#"(\x -> \y -> y) (builtin::abort "stop")"#),
            (
                "",
                r#"(\x -> \y -> y) (if true: builtin::abort "a" else: builtin::abort "b")"#,
            ),
            ("", r#"{my v = builtin::abort "stop"; (\x -> \y -> y) v}"#),
            (
                r#"our fail(): never = builtin::abort "stop"
"#,
                r#"(\x -> \y -> y) (fail())"#,
            ),
            ("", r#"(\x -> \y -> \z -> z) 1 (builtin::abort "stop")"#),
            (
                "",
                r#"(\x -> if true: (\y -> y) else: (\z -> z)) (builtin::abort "stop")"#,
            ),
            ("", r#"{my v = builtin::abort "stop"; \y -> y}"#),
            ("", r#"{builtin::abort "stop"; \y -> y}"#),
        ] {
            let source = format!("{prefix}pub f(): {annotation} = {body}\nsay 3");
            let mut out = Vec::new();
            compile(&source).run(&mut out, 100).unwrap();
            assert_eq!(out, b"3\n", "{source}");
        }
    }
}

#[test]
fn callable_result_evidence_does_not_cross_a_potentially_nonreturning_cast() {
    for annotation in ["str", "never"] {
        for body in [
            r#"{my a: int = true; \x -> x}"#,
            r#"{my a = (\(x:int) y -> y) true; \x -> x}"#,
            r#"{my a = ((\(x:int) y -> y) true); \x -> x}"#,
            r#"{(\(x:int) y -> y) true; \x -> x}"#,
            "keep true",
        ] {
            let source = format!(
                r#"cast(x: bool): int = builtin::abort "stop"
pub keep (x:int) y = y
pub f(): {annotation} = {body}
say 3"#,
            );
            let mut out = Vec::new();
            compile(&source).run(&mut out, 100).unwrap();
            assert_eq!(out, b"3\n", "{source}");
        }
    }
}

#[test]
fn callable_result_evidence_preserves_ordinary_forcing() {
    for source in [
        r#"pub f(): int = (\x -> x) (builtin::abort "stop")
say 3"#,
        r#"pub f(): int = (\x -> \y -> y) 1 3
say: f()"#,
        "pub keep x y = y\npub f(): int = keep 1 3\nsay: f()",
    ] {
        let mut out = Vec::new();
        compile(source).run(&mut out, 100).unwrap();
        assert_eq!(out, b"3\n", "{source}");
    }
}

#[test]
fn written_bottom_result_survives_type_grouping() {
    let lib = Prelude::standard().unwrap();
    for annotation in ["(never)", "((never))"] {
        for body in ["7", r#"\x -> x"#] {
            let src = format!("pub f(): {annotation} = {body}\nsay 3");
            let error = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
            let origins = error.origins.expect(&src);
            assert_eq!(origins.expected.ty, "never");
            assert_eq!(&src[origins.expected.range], "never");
            assert!(lib.inspect_script(src.into()).is_err());
        }
        let src = format!(
            r#"pub f(): {annotation} = builtin::abort "stop"
say 3"#
        );
        check(&src, &[("f", "() -> never")]);
        let mut out = Vec::new();
        compile(&src).run(&mut out, 100).unwrap();
        assert_eq!(out, b"3\n");
    }
    for (src, wanted) in [
        ("type never = int\npub f(): (never) = 7\nsay: f()", "7\n"),
        (
            "enum never = only\npub f(): ((never)) = never::only\nsay: f()",
            "only\n",
        ),
        (
            r#"pub f(): (never) = (\x -> \y -> y) (builtin::abort "stop")
say 3"#,
            "3\n",
        ),
        (
            r#"cast(x: bool): int = builtin::abort "stop"
pub f(): (never) = {my a = (\(x:int) y -> y) true; \x -> x}
say 3"#,
            "3\n",
        ),
    ] {
        let mut out = Vec::new();
        compile(src).run(&mut out, 100).unwrap();
        assert_eq!(out, wanted.as_bytes(), "{src}");
    }
}
