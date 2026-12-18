//! §5.4–5.5c. A computation argument can still be pending when
//! its partial application is stored in a record or a default.
use super::*;

#[test]
fn projection_preserves_an_opened_computation_permission() {
    let defs = "act ask:
    our get: () -> int
my choose x (a: [ask] _) = a
our hold x = {run:(choose x),}
our move b x = if b: hold x else: ({})
our copy x = {..(hold x), extra:2}";
    check(
        defs,
        &[
            ("hold", "any -> {run: 'a ['r[ask]] -> ['r] 'a}"),
            ("move", "bool -> any -> {}"),
            ("copy", "any -> {extra: int, run: 'a ['r[ask]] -> ['r] 'a}"),
        ],
    );
    check(
        &defs.replace("[ask]", "[_]"),
        &[
            ("hold", "any -> {run: 'a ['r[_]] -> ['r] 'a}"),
            ("move", "bool -> any -> {}"),
            ("copy", "any -> {extra: int, run: 'a ['r[_]] -> ['r] 'a}"),
        ],
    );
}

#[test]
fn select_the_callback_before_forcing_its_argument() {
    let defs = "act ask:
    our get: () -> int
my one x (v: [ask] _) = 1
my two x (v: [ask] _) = 2
my make b = if b: ({run:(one 0),}) else: ({})
my read {run=(two 0)} = run (ask::get())
our both b = read (make b)";
    let calls = "
catch (both true): ask::get(), k -> 77
catch (both false): ask::get(), k -> 77";
    // An unknown callback in 'read' can be strict, so the inferred row
    // must still allow the request even when both concrete functions skip it.
    check(defs, &[("both", "bool -> [ask] int")]);
    for call in ["run (ask::get())", "run(ask::get())", "ask::get() | run"] {
        let body = defs.replace("run (ask::get())", call);
        for (source, expected) in [
            (body.clone(), ["1", "2"]),
            (body.replace("(v: [ask] _) = 2", "v = 2"), ["1", "77"]),
            (body.replace("(v: [ask] _) = 1", "v = 1"), ["77", "2"]),
            (body.replace("= 2\n", "= v\n"), ["1", "77"]),
        ] {
            let src = source + calls;
            assert_eq!(
                compile(&src).run(&mut Vec::new(), 128).unwrap(),
                expected,
                "{src}"
            );
        }
    }
}

#[test]
fn the_argument_plan_is_shared_by_every_target_of_a_call() {
    let src = "my up {n=4} x = n
my down r x = 2
my choose b = if b: up else: down
our both b = (choose b)(3)
both true
both false
(choose true)(3)
(choose false)(3)";
    check(src, &[("both", "bool -> int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["4", "2", "4", "2"]
    );
    for unit in ["()", "(())"] {
        let source = src.replace("(3)", unit);
        check(&source, &[("both", "bool -> int")]);
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 128).unwrap(),
            ["4", "2", "4", "2"]
        );
    }
    for (domain, bad) in [
        ("{n}", "(choose b)(3)"),
        ("{n}", "(choose b)()"),
        ("r", "(choose b) ()"),
        ("r", "(choose b) 3"),
        ("r", "3 | (choose b)"),
    ] {
        let source = src
            .split("both true")
            .next()
            .unwrap()
            .replace("down r x", &format!("down {domain} x"))
            .replace("(choose b)(3)", bad);
        let e = Prelude::standard()
            .unwrap()
            .compile_script(source.clone().into())
            .err()
            .unwrap();
        assert_eq!(e.cause, Cause::InconsistentTypes, "{source}");
    }
}

#[test]
fn callback_defaults_contribute_to_the_arrow_through_records_and_spreads() {
    for (other, call) in [
        ("({run:right,})", "(make b).run"),
        ("({})", "({..(make b),run:right}).run"),
    ] {
        let src = format!(
            r#"act ask:
    our get: () -> int
my left {{n=ask::get()}} x = n
my right {{m=2}} x = m
my outside(a:[ask] _) = catch a: ask::get(), k -> k 8
my make b = if b: ({{run:left,}}) else: {other}
our through b = {call}(1)
our named b = {call}(1,n=true,m="y")
outside (through true)
outside (through false)
named true
named false"#
        );
        check(
            &src,
            &[
                ("through", "bool -> [ask] int"),
                ("named", "bool -> [ask] int | str | bool"),
            ],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["8", "2", "true", "\"y\""]
        );
    }
}

#[test]
fn ordinary_callback_domains_never_drop_a_leading_record() {
    for prefix in ["my", "our"] {
        let defs = format!("{prefix} f g = g(2)\nmy h {{n=4}} x = n");
        for use_ in ["f h", "our bad () = f h"] {
            let source = format!("{defs}\n{use_}");
            let e = Prelude::standard()
                .unwrap()
                .compile_script(source.clone().into())
                .err()
                .unwrap();
            assert_eq!(e.cause, Cause::InconsistentTypes, "{source}");
        }
    }

    let src = r#"our f g = g(2)
my h {n=({say 1; 4})} x = n
my twice g = (f g, f g)
twice (h {})
say 9
twice (\x -> h({}, x))"#;
    check(src, &[("f", "(int -> ['e] 'a) -> ['e] 'a")]);
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 128).unwrap(),
        ["(4, 4)", "()", "(4, 4)"]
    );
    assert_eq!(out, b"1\n9\n1\n1\n");
}

#[test]
fn the_explicit_lambda_defers_both_stages_until_invocation() {
    let src = r#"act ask:
    our get: () -> int
my h {n=ask::get()} x = n
our f g = g(2)
our staged () = h {}
our delayed () = \x -> h({},x)
our run () = f (\x -> h({},x))
our supplied () = f (\x -> h(x,n=true))
catch run(): ask::get(), k -> k 4
supplied()"#;
    check(
        src,
        &[
            ("f", "(int -> ['e] 'a) -> ['e] 'a"),
            ("staged", "() -> [ask] any -> int"),
            ("delayed", "() -> any -> [ask] int"),
            ("run", "() -> [ask] int"),
            ("supplied", "() -> [ask] int | bool"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["4", "true"]
    );

    let src = r#"our f g = g(2)
our captured x = f (\y -> x)
our shadow x = (f (\x -> x),x)
captured true
shadow "ok""#;
    check(
        src,
        &[
            ("f", "(int -> ['e] 'a) -> ['e] 'a"),
            ("captured", "'a -> 'a"),
            ("shadow", "'a -> (int, 'a)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", r#"(2, "ok")"#]
    );
}
