//! §5.4. A grant belongs to a crossing, not to a variable name.
use super::*;
use yu_core::effect::infer::Row;
use yu_syntax::SyntaxKind as K;

fn swap(params: &str) -> String {
    format!(
        "act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h({params},x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    ask::more(), j -> h(f,g,j 7)
our run ()=h(left,right,ask::get()*10000+ask::get()*100+ask::get())
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())"
    )
}

fn roots(source: &str) -> Vec<String> {
    compile(source).run(&mut Vec::new(), 256).unwrap()
}

#[test]
fn returning_to_a_granted_parameter_never_undoes_an_intermediate_denial() {
    for (params, a, b, escapes, value) in [
        ("f: () -> [ask] int,g", "[ask]", "", true, "84443"),
        ("f,g: () -> [ask] int", "", "[ask]", true, "434443"),
        (
            "f: _ -> [ask] int,g: () -> [_] _",
            "[ask]",
            "[_]",
            false,
            "80908",
        ),
        ("f: () -> [ask] _,g: _ -> int", "[ask]", "", true, "84443"),
    ] {
        let src = swap(params);
        let h = format!(
            "(() -> ['e{a}] int) -> (() -> ['e1{b}] int) -> 'a [ask, 'r] -> ['e, 'r, 'e1] 'a"
        );
        let run = if escapes {
            "() -> [ask] int"
        } else {
            "() -> int"
        };
        let decl = src.split_once("\nmy outer").unwrap().0;
        check(decl, &[("h", &h), ("run", run)]);
        assert_eq!(roots(&src), [value]);
        if escapes {
            let err = Prelude::standard()
                .unwrap()
                .compile_script(format!("{decl}\nrun ()").into())
                .err()
                .unwrap();
            assert!(matches!(err.cause, Cause::Unhandled(_)));
        }
    }
}

#[test]
fn only_the_common_parent_is_handled_on_every_trip() {
    let source = "act ask:
    our get: () -> int
    our more: () -> int
act other:
    our read: () -> int
my left ()=other::read() + ask::more()
my right ()=other::read() + ask::more()
our h(f: () -> [ask,other] int,g: () -> [other] int,x:[ask,other] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    other::read(), l -> h(f,g,l 1)
    ask::more(), j -> h(f,g,j 7)
our run ()=h(left,right,ask::get()*10000+ask::get()*100+ask::get())
my outer (x:[ask,other] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())";
    for grant in ["[ask,other]", "[_]"] {
        let src = source.replacen("[ask,other]", grant, 1);
        let ty = if grant == "[_]" {
            "[_]"
        } else {
            "[ask, other]"
        };
        let h = format!(
            "(() -> ['e{ty}] int) -> (() -> ['e1[other]] int) -> 'a [ask, other, 'r] -> ['e, 'r, 'e1] 'a"
        );
        check(&src, &[("h", &h), ("run", "() -> [ask] int")]);
        assert_eq!(roots(&src), ["84343"]);
        let script = compile(&format!("{src}\nour both ()=left ()"));
        let schemes = script.schemes();
        let raw = schemes[2]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0);
        assert_eq!(raw.len(), 2);
        let protected: Row = raw
            .iter()
            .cloned()
            .map(|mut m| {
                m.weight = vec![1, -1];
                m
            })
            .collect();
        let exposed = schemes[1]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0);
        assert_eq!(exposed.len(), 1);
        for i in 0..2 {
            let mut args = [Row::new(), Row::new()];
            args[i] = &raw | &protected;
            let call = schemes[0]
                .1
                .activate(&args, &[Row::new(), Row::new(), Row::new()])
                .unwrap();
            assert_eq!(call.steps, [Row::new(), Row::new(), &protected | &exposed]);
        }
    }
}

#[test]
fn an_earlier_denial_stays_with_its_closure_when_the_other_parameter_is_visible() {
    let src = "act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h(f: () -> [ask] int,g: () -> [ask] int,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    ask::more(), j -> h(f,g,j 7)
my relay u=h(u,right,ask::get()*10000+ask::get()*100+ask::get())
our run ()=relay left
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())";
    assert_eq!(roots(src), ["430943"]);
}

#[test]
fn three_way_rotation_and_repeated_shots_preserve_old_and_new_callbacks() {
    let cycle = r"act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h(f: () -> [ask] int,g: () -> [_] int,w,x:[ask] _)=catch x:
    ask::get(), k -> h(g,w,f,k (f ()))
    ask::more(), j -> h(f,g,w,j 7)
our run ()=h(left,right,(\_ -> ask::more()+3),ask::get()*1000000+ask::get()*10000+ask::get()*100+ask::get())
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())";
    assert_eq!(roots(cycle), ["8094543"]);
    let branches = "act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h(f: () -> [ask] int,g,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ())) + h(f,g,k (f ()))
    ask::more(), j -> h(f,g,j 7)
our run ()=h(left,right,ask::get()*100+ask::get())
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())";
    assert_eq!(roots(branches), ["3304"]);
    let repeated = "act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h(f: () -> [ask] int,g,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    ask::more(), j -> h(f,g,j 7) + h(f,g,j 8)
our run ()=h(left,right,ask::get()*100+ask::get())
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())";
    assert_eq!(roots(repeated), ["1788"]);
}

#[test]
fn typed_unit_callbacks_rotate_in_a_recursive_function_without_changing_contracts() {
    let source = r#"our go(n: int, f: () -> int, g: () -> int): int =
    if n == 0: f()*10+g() else: go(n-1,g,f)
go(0, \() -> 1, \() -> 2)
go(1, \() -> 1, \() -> 2)
go(2, \() -> 1, \() -> 2)
go(3, \() -> 1, \() -> 2)"#;
    assert_eq!(roots(source), ["12", "21", "12", "21"]);
    assert_eq!(
        roots(&source.replace("() -> int", "() -> [] int")),
        ["12", "21", "12", "21"]
    );
    assert_eq!(roots(&source.replace("n-1,g,f", "n-1,f,g")), ["12"; 4]);
    assert_eq!(roots(&source.replace("\\() -> 2", "\\() -> 1")), ["11"; 4]);
}

#[test]
fn a_direct_tail_wrapper_snapshots_the_previous_callback() {
    let source = r#"our go(n: int, f: () -> int): int =
    if n == 0: f() else: go(n-1, \() -> f()+1)
go(0, \() -> 10)
go(1, \() -> 10)
go(2, \() -> 10)
go(3, \() -> 10)
go(2, \() -> 30)"#;
    assert_eq!(roots(source), ["10", "11", "12", "13", "32"]);
    assert_eq!(
        roots(&source.replace("f()+1", "f()")),
        ["10", "10", "10", "10", "30"]
    );
    assert_eq!(
        roots("our count(n: int): int = if n == 0: 12 else: count(n-1)\ncount(3)"),
        ["12"]
    );
}

#[test]
fn a_recursive_callback_keeps_its_outer_handler_through_rotation_and_wrapping() {
    let outer = r#"act ask:
    our get: () -> int
our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
"#;
    for (body, expected) in [
        (
            r#"our go(n: int, f: () -> int, g: () -> int): (int, int) =
    if n == 0: (f(), g()) else: go(n-1, g, f)
our left() = 100 + ask::get()
our right() = 200 + ask::get()
say: run(9, go(0, left, right))
say: run(9, go(1, left, right))
say: run(8, go(2, left, right))"#,
            "(109, 209)\n(209, 109)\n(108, 208)\n",
        ),
        (
            r#"our go(n: int, f: () -> int): int =
    if n == 0: f() else: go(n-1, \() -> f()+1)
our z() = ask::get()
say: run(9, go(0, z))
say: run(9, go(2, z))
say: run(8, go(3, z))"#,
            "9\n11\n11\n",
        ),
    ] {
        let mut stdout = Vec::new();
        let roots = compile(&format!("{outer}{body}"))
            .run(&mut stdout, 256)
            .unwrap();
        assert_eq!(roots, ["()"; 3]);
        assert_eq!(String::from_utf8(stdout).unwrap(), expected);
    }
}

#[test]
fn a_named_tail_wrapper_uses_its_local_definition_and_old_callback() {
    let source = r#"my g() = 99
our go(n: int, f: () -> int): int = if n == 0: f() else:
    my g() = f()+1
    go(n-1, g)
go(3, \() -> 7)
go(2, \() -> 30)
g()"#;
    check(source, &[("go", "int -> (() -> ['e] int) -> ['e] int")]);
    assert_eq!(roots(source), ["10", "32", "99"]);
    let bad = source.replace("-> 7)", "-> true)");
    assert!(matches!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    ));
}

#[test]
fn a_named_recursive_callback_does_not_move_its_handler_boundary() {
    let program = r#"act ask:
    our get: () -> int
our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
our go(n: int, f: () -> int): int = if n == 0: f() else:
    my g() = f()+1
    go(n - 1, g)
our z() = ask::get()
"#;
    let root = format!("{program}run(9, go(2, z))\nrun(8, go(3, z))");
    assert_eq!(roots(&root), ["11", "11"]);
    let unhandled = format!("{program}go(2, z)");
    assert!(matches!(
        Prelude::standard()
            .unwrap()
            .compile_script(unhandled.into())
            .err()
            .unwrap()
            .cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn inferred_unit_callbacks_can_be_replaced_and_swapped_in_a_tail_call() {
    let replace = r#"our go(n: int, f) = if n == 0: f() else:
    my g() = f()
    go(n-1, g)
go(3, \() -> 7)"#;
    check(replace, &[("go", "int -> (() -> ['e] 'a) -> ['e] 'a")]);
    assert_eq!(roots(replace), ["7"]);

    let swap = r#"our go(n: int, f, g) = if n == 0: f()*10+g() else: go(n-1,g,f)
go(0, \() -> 1, \() -> 2)
go(1, \() -> 1, \() -> 2)
go(2, \() -> 1, \() -> 2)
go(3, \() -> 1, \() -> 2)"#;
    assert_eq!(roots(swap), ["12", "21", "12", "21"]);
    // These alternatives have the same source body but different captures.
    let shared = format!(
        "my make(x: int) = \\() -> x\n{}",
        swap.replace("\\() -> 1, \\() -> 2", "make(1), make(2)")
    );
    assert_eq!(roots(&shared), ["12", "21", "12", "21"]);

    for bad in [
        swap.replace("-> 2)", "-> false)"),
        swap.replace("\\() -> 2", "\\(x : int) -> x"),
    ] {
        assert!(matches!(
            Prelude::standard()
                .unwrap()
                .compile_script(bad.into())
                .err()
                .unwrap()
                .cause,
            Cause::InconsistentTypes
        ));
    }
}

#[test]
fn a_recursive_wrapper_freezes_the_current_scalar_argument() {
    let source = r#"our go(n: int, f) = if n == 0: f() else:
    my g() = f()+n
    go(n-1, g)
go(0, \() -> 17)
go(1, \() -> 17)
go(3, \() -> 17)
go(3, \() -> 70)"#;
    assert_eq!(roots(source), ["17", "18", "23", "76"]);
}

const SCALAR_CASE_CALLBACK: &str = r#"our go(n: int, f: () -> int): int = case n:
    0 -> f()
    _ -> go(n - 1, \() -> f() + n)
"#;

#[test]
fn a_scalar_case_wrapper_saves_its_callback_and_current_argument() {
    let source = format!(
        "{SCALAR_CASE_CALLBACK}{}",
        r#"go(0, \() -> 7)
go(1, \() -> 7)
go(3, \() -> 7)
go(3, \() -> 30)"#
    );
    check(&source, &[("go", "int -> (() -> ['e] int) -> ['e] int")]);
    assert_eq!(roots(&source), ["7", "8", "13", "36"]);

    let bad = source.replace(r#"go(3, \() -> 30)"#, r#"go(3, \() -> true)"#);
    let err = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn a_scalar_case_wrapper_does_not_absorb_a_captured_effect() {
    let source = format!(
        r#"act ask:
    our get: () -> int
my run (action:[ask] _) = catch action:
    ask::get(), k -> k 9
{SCALAR_CASE_CALLBACK}my get () = ask::get()
run (go(3, get))"#
    );
    assert_eq!(roots(&source), ["15"]);

    let unhandled = source.replace("run (go(3, get))", "go(3, get)");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(unhandled.into())
        .err()
        .unwrap();
    assert!(matches!(err.cause, Cause::Unhandled(_)));
}

#[test]
fn a_fresh_callback_survives_a_recursive_call_that_keeps_a_caller() {
    let source = r#"our go(n: int, f: () -> int): int =
    if n == 0: f() else: 100 + go(n-1, \() -> f()+1)
go(0, \() -> 7)
go(1, \() -> 7)
go(3, \() -> 7)"#;
    assert_eq!(roots(source), ["7", "108", "310"]);
    let named = r#"our go(n: int, f: () -> int): int = if n == 0: f() else:
    my g() = f()+n
    (100*n) + go(n-1, g)
go(3, \() -> 17)"#;
    assert_eq!(roots(named), ["623"]);
    let left = named.replace("(100*n) + go(n-1, g)", "go(n-1, g) + (100*n)");
    assert_eq!(roots(&left), ["623"]);

    let effects = r#"act ask:
    our get: () -> int
our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
our go(n: int, f: () -> int): int = if n == 0: f() else:
    my g() = f()+n
    (100*n) + go(n-1, g)
our z() = ask::get()
"#;
    assert_eq!(roots(&format!("{effects}run(9, go(3, z))")), ["615"]);
    assert!(matches!(
        Prelude::standard()
            .unwrap()
            .compile_script(format!("{effects}go(3, z)").into())
            .err()
            .unwrap()
            .cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn a_unit_forwarder_does_not_expose_the_handlers_added_by_recursion() {
    let prefix = r#"act ask:
    our get: () -> int
our run(n: int, a: [ask] _) = catch a:
    ask::get(), k -> run(n, k n)
    v -> v
our z() = ask::get()
our go(n: int, f: () -> int): int = if n == 0: f() else:
"#;
    let cases = "\nrun(9, go(0, z))\nrun(8, go(1, z))\nrun(9, go(3, z))\nrun(8, go(4, z))";
    for body in [
        "    run(n, go(n-1, f))",
        r#"    run(n, go(n-1, \() -> f()))"#,
        "    my g() = f()\n    run(n, go(n-1, g))",
    ] {
        let src = format!("{prefix}{body}{cases}");
        assert_eq!(roots(&src), ["9", "8", "9", "8"]);
        let bad = format!("{prefix}{body}\ngo(2, z)");
        assert!(matches!(
            Prelude::standard()
                .unwrap()
                .compile_script(bad.into())
                .err()
                .unwrap()
                .cause,
            Cause::Unhandled(_)
        ));
    }
}

const NUMBERED: &str = r#"act ask:
    our get: () -> int
our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
"#;

#[test]
fn a_fresh_recursive_closure_sees_only_its_own_installation_and_older_handlers() {
    let src = format!(
        r#"{NUMBERED}our go(n: int, f) = if n == 0: f() else:
    my g() = f() * 10 + ask::get()
    run(n, go(n - 1, g))
run(9, go(3, \() -> ask::get()))
run(8, go(4, \() -> ask::get()))"#
    );
    assert_eq!(roots(&src), ["9321", "84321"]);
    let without_inner = src.replace("run(n, go(n - 1, g))", "go(n - 1, g)");
    assert_eq!(roots(&without_inner), ["9999", "88888"]);
    let curried = src.replace("go(n - 1, g)", "go (n - 1) g");
    assert_eq!(roots(&curried), ["9321", "84321"]);
    let increment = format!(
        r#"{NUMBERED}our go(n: int, f: () -> int): int = if n == 0: f() else:
    run(n, go(n - 1, \() -> f() + 1))
run(9, go(3, \() -> ask::get()))"#
    );
    assert_eq!(roots(&increment), ["12"]);
}

#[test]
fn case_arms_capture_the_previous_callback_before_installing_the_next_handler() {
    let go = r#"our go(n: int, f) = case n == 0:
    true -> f()
    false ->
        my g() = f() * 10 + ask::get()
        run(n, go(n - 1, g))"#;
    let invocations = r#"run(9, go(3, \() -> ask::get()))
run(8, go(4, \() -> ask::get()))"#;
    let integer = go
        .replace("case n == 0:", "case n:")
        .replace("true ->", "0 ->")
        .replace("false ->", "_ ->");
    let anonymous = go.replace(
        "false ->\n        my g() = f() * 10 + ask::get()\n        run(n, go(n - 1, g))",
        r"false -> run(n, go(n - 1, \() -> f() * 10 + ask::get()))",
    );
    for definition in [go, &integer, &anonymous] {
        assert_eq!(
            roots(&format!("{NUMBERED}{definition}\n{invocations}")),
            ["9321", "84321"]
        );
    }
    let no_install = go.replace("run(n, go(n - 1, g))", "go(n - 1, g)");
    assert_eq!(
        roots(&format!("{NUMBERED}{no_install}\n{invocations}")),
        ["9999", "88888"]
    );
    // Without the outer handler, the callback's own operation stays unhandled.
    let unhandled = format!(
        r"{NUMBERED}{go}
go(3, \() -> ask::get())"
    );
    assert!(matches!(
        Prelude::standard()
            .unwrap()
            .compile_script(unhandled.into())
            .err()
            .unwrap()
            .cause,
        Cause::Unhandled(_)
    ));
    // A computed subject runs in its caller exactly once per activation.
    let tick = r#"act tick:
    our stop: int -> bool
our clock(action: [tick] _) = catch action:
    tick::stop(n), k -> {say n; clock(k (n == 0))}
    v -> v"#;
    let go = go.replace("case n == 0:", "case tick::stop(n):");
    let call = r"run(9, go(3, \() -> ask::get()))";
    let mut stdout = Vec::new();
    let script = compile(&format!("{NUMBERED}{tick}\n{go}\nclock({call})"));
    assert_eq!(script.run(&mut stdout, 256).unwrap(), ["9321"]);
    assert_eq!(stdout, b"3\n2\n1\n0\n");
}

#[test]
fn a_rotated_callback_remembers_the_first_denial_across_repeated_handler_addresses() {
    let src = format!(
        r#"{NUMBERED}our go(n: int, f: () -> [ask] _, g) =
    if n == 0: f() * 10 + g() else: run(n, go(n - 1, g, f))
our z() = ask::get()
our left() = 100 + ask::get()
our right() = 200 + ask::get()
run(9, go(0, z, z))
run(9, go(1, z, z))
run(9, go(2, z, z))
run(9, go(3, z, z))
run(9, go(4, z, z))
run(9, go(3, left, right))
run(9, go(4, left, right))"#
    );
    let pair = src.replace("f() * 10 + g()", "(f(), g())");
    assert_eq!(
        roots(&pair),
        [
            "(9, 9)",
            "(9, 1)",
            "(2, 9)",
            "(9, 3)",
            "(4, 9)",
            "(209, 103)",
            "(104, 209)"
        ]
    );
    for source in [src.clone(), src.replace("-> [ask] _", "-> [ask] int")] {
        assert_eq!(
            roots(&source),
            ["99", "91", "29", "93", "49", "2193", "1249"]
        );
    }
}

#[test]
fn a_scalar_case_exchanges_recursive_callbacks_in_parallel() {
    let pure = r#"our go(n: int, f, g) = case n:
    0 -> f() * 10 + g()
    _ -> go(n - 1, g, f)
go(2, \() -> 1, \() -> 2)
go(3, \() -> 1, \() -> 2)"#;
    assert_eq!(roots(pure), ["12", "21"]);
    for grouped in [
        pure.replace("case n:", "case (n):"),
        pure.replace("n - 1, g, f", "n - 1, ((g)), (f)"),
    ] {
        assert_eq!(roots(&grouped), ["12", "21"]);
    }
    let effects = format!(
        r#"{NUMBERED}our go(n: int, f: () -> [ask] _, g) = case n:
    0 -> f() * 10 + g()
    _ -> run(n, go(n - 1, g, f))
our z() = ask::get()
run(9, go(0, z, z))
run(9, go(1, z, z))
run(9, go(2, z, z))
run(9, go(3, z, z))
run(9, go(4, z, z))"#
    );
    assert_eq!(roots(&effects), ["99", "91", "29", "93", "49"]);
}

#[test]
fn a_grouped_ml_prefix_preserves_recursive_callback_routes() {
    let plain = r#"our go(n: int, f, g) = if n == 0: f() * 10 + g() else: go (n - 1) g f
go(2, \() -> 1, \() -> 2)
go(3, \() -> 1, \() -> 2)"#;
    assert_eq!(roots(plain), ["12", "21"]);
    for call in ["(go (n - 1)) g f", "((go (n - 1)) g) f", "(go (n - 1) g) f"] {
        assert_eq!(
            roots(&plain.replace("go (n - 1) g f", call)),
            ["12", "21"],
            "{call}"
        );
    }
    let tuple = plain.replace("go (n - 1) g f", "(go (n - 1),) g f");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(tuple.into())
            .is_err()
    );

    let handled = format!(
        r#"{NUMBERED}our go(n: int, f: () -> [ask] _, g) =
    if n == 0: f() * 10 + g() else: run(n, (go (n - 1)) g f)
our z() = ask::get()
run(9, go(0, z, z))
run(9, go(1, z, z))
run(9, go(2, z, z))
run(9, go(3, z, z))
run(9, go(4, z, z))"#
    );
    assert_eq!(roots(&handled), ["99", "91", "29", "93", "49"]);
}

#[test]
fn a_final_scalar_binding_preserves_recursive_callback_exchange() {
    let pure = r#"our go(n: int, f, g) = case n:
    0 -> f() * 10 + g()
    remaining -> go(remaining - 1, g, f)
(go(3, \() -> 1, \() -> 2), go(2, \() -> 1, \() -> 2))"#;
    assert_eq!(roots(pure), ["(21, 12)"]);
    assert_eq!(roots(&pure.replace("case n:", "case ((n)):")), ["(21, 12)"]);
    assert_eq!(
        roots(&pure.replace("remaining - 1, g, f", "remaining - 1, f, g")),
        ["(12, 12)"]
    );
    let guarded = pure.replace("remaining ->", "remaining if n > 0 ->");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(guarded.as_str().into())
        .err()
        .expect("a guard does not cover every remaining integer");
    assert_eq!(error.cause, Cause::NonExhaustiveCase);
    let handled = format!(
        r#"{NUMBERED}our go(n: int, f: () -> [ask] _, g) = case n:
    0 -> f() * 10 + g()
    remaining -> run(remaining, go(remaining - 1, g, f))
our z() = ask::get()
run(9, go(0, z, z))
run(9, go(1, z, z))
run(9, go(2, z, z))
run(9, go(3, z, z))
run(9, go(4, z, z))"#
    );
    assert_eq!(roots(&handled), ["99", "91", "29", "93", "49"]);
}

#[test]
fn a_boolean_case_preserves_recursive_callback_exchange() {
    let pure = r#"our go(n: int, done: bool, f, g) = case done:
    true -> f() * 10 + g()
    false -> go(n - 1, n == 1, g, f)
go(2, false, \() -> 1, \() -> 2)
go(3, false, \() -> 1, \() -> 2)"#;
    assert_eq!(roots(pure), ["12", "21"]);
    let handled = format!(
        r#"{NUMBERED}our go(n: int, done: bool, f: () -> [ask] _, g) = case done:
    true -> f() * 10 + g()
    false -> run(n, go(n - 1, n == 1, g, f))
our z() = ask::get()
run(9, go(0, true, z, z))
run(9, go(1, false, z, z))
run(9, go(2, false, z, z))
run(9, go(3, false, z, z))
run(9, go(4, false, z, z))"#
    );
    assert_eq!(roots(&handled), ["99", "91", "29", "93", "49"]);
    let grouped = handled
        .replace("case done:", "case ((done)):")
        .replace("n == 1, g, f", "n == 1, ((g)), (f)");
    assert_eq!(roots(&grouped), ["99", "91", "29", "93", "49"]);
}

#[test]
fn a_computed_boolean_case_evaluates_the_subject_before_rotating_callbacks() {
    let go = r#"our go(n: int, f, g) = case n == 0:
    true -> f() * 10 + g()
    false -> go(n - 1, g, f)"#;
    let calls = r#"go(2, \() -> 1, \() -> 2)
go(3, \() -> 1, \() -> 2)"#;
    for test in ["n == 0", "((0)) == (n)"] {
        assert_eq!(
            roots(&format!("{}\n{calls}", go.replace("n == 0", test))),
            ["12", "21"]
        );
    }

    // The ordinary case uses its caller's handler once per activation.
    let effect = r#"act tick:
    our stop: int -> bool
our clock(action: [tick] _)=catch action:
    tick::stop(n), k -> {say n; clock(k (n == 0))}
    v -> v"#;
    let mut stdout = Vec::new();
    let src = format!(
        "{effect}\n{}\n{}",
        go.replace("n == 0", "tick::stop(n)"),
        calls
            .lines()
            .map(|call| format!("clock({call})"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert_eq!(compile(&src).run(&mut stdout, 256).unwrap(), ["12", "21"]);
    assert_eq!(stdout, b"2\n1\n0\n3\n2\n1\n0\n");

    for (subject, junction) in [("n", false), ("any [false, true]", true)] {
        let source = format!("{}\n{calls}", go.replace("n == 0", subject));
        let err = Prelude::standard()
            .unwrap()
            .compile_script(source.into())
            .err()
            .unwrap();
        if junction {
            // Unlike if, case must not introduce a junction handler.
            assert!(matches!(err.cause, Cause::Unhandled(_)));
        } else {
            assert_eq!(err.cause, Cause::InconsistentTypes);
        }
    }
}

#[test]
fn a_computed_case_preserves_each_arguments_signed_permission() {
    let src = format!(
        r#"{NUMBERED}our go(n: int, f: () -> [ask] _, g) = case n == 0:
    true -> f() * 10 + g()
    false -> run(n, go(n - 1, g, f))
our z() = ask::get()
run(9, go(0, z, z))
run(9, go(1, z, z))
run(9, go(2, z, z))
run(9, go(3, z, z))
run(9, go(4, z, z))"#
    );
    assert_eq!(roots(&src), ["99", "91", "29", "93", "49"]);
}

#[test]
fn a_final_boolean_wildcard_preserves_recursive_callback_routes() {
    let lib = Prelude::standard().unwrap();
    let literal = format!(
        r#"{NUMBERED}pub go(n: int, f: () -> [ask] _, g) = case n == 0:
    true -> f() * 10 + g()
    false -> run(n, go(n - 1, g, f))
our z() = ask::get()
run(9, go(0, z, z))
run(9, go(1, z, z))
run(9, go(2, z, z))
run(9, go(3, z, z))
run(9, go(4, z, z))"#
    );
    let (_, types) = lib.inspect_script(literal.clone().into()).unwrap();
    for source in [
        literal.replace("false -> run", "_ -> run"),
        literal
            .replace("case n == 0:", "case n > 0:")
            .replace("true -> f()", "false -> f()")
            .replace("false -> run", "_ -> run"),
    ] {
        let (script, actual) = lib.inspect_script(source.clone().into()).unwrap();
        assert_eq!(actual, types, "{source}");
        assert_eq!(
            script.run(&mut vec![], 256).unwrap(),
            ["99", "91", "29", "93", "49"],
            "{source}"
        );
    }

    let tick = r#"act tick:
    our stop: int -> bool
our clock(action: [tick] _) = catch action:
    tick::stop(n), k -> {say n; clock(k (n == 0))}
    v -> v"#;
    let fresh = format!(
        r#"{NUMBERED}{tick}
our go(n: int, f) = case tick::stop(n):
    true -> f()
    _ ->
        my g() = f() * 10 + ask::get()
        run(n, go(n - 1, g))
clock(run(9, go(3, \() -> ask::get())))"#
    );
    let mut stdout = Vec::new();
    assert_eq!(compile(&fresh).run(&mut stdout, 256).unwrap(), ["9321"]);
    assert_eq!(stdout, b"3\n2\n1\n0\n");

    // Other patterns keep their existing order and type checks.
    assert_eq!(roots("case true: _ -> 1, false -> 0"), ["1"]);
    let err = lib
        .inspect_script("case 7: true -> 1, _ -> 0".into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn a_final_boolean_name_binds_the_evaluated_subject_during_recursive_routing() {
    let lib = Prelude::standard().unwrap();
    let literal = format!(
        r#"{NUMBERED}pub go(n: int, f: () -> [ask] _, g) = case n == 0:
    true -> f() * 10 + g()
    false -> run(n, go(n - 1, g, f))
our z() = ask::get()
run(9, go(0, z, z))
run(9, go(1, z, z))
run(9, go(2, z, z))
run(9, go(3, z, z))
run(9, go(4, z, z))"#
    );
    let (_, types) = lib.inspect_script(literal.clone().into()).unwrap();
    let false_binding = literal
        .replace("case n == 0:", "case {say n; n == 0}:")
        .replace("false -> run", "other -> if other: 888 else: run");
    let positive_binding = literal
        .replace("case n == 0:", "case n > 0:")
        .replace("true -> f()", "false -> f()")
        .replace(
            "false -> run(n, go(n - 1, g, f))",
            "other -> if other: run(n, go(n - 1, g, f)) else: 888",
        );

    let mut stdout = Vec::new();
    let expected = ["99", "91", "29", "93", "49"];
    assert_eq!(
        compile(&false_binding).run(&mut stdout, 256).unwrap(),
        expected
    );
    assert_eq!(stdout, b"0\n1\n0\n2\n1\n0\n3\n2\n1\n0\n4\n3\n2\n1\n0\n");
    // Subject bindings expire before either arm. Effects in their
    // initializers and in sibling statements run once, in order.
    let printed_literal = literal.replace("case n == 0:", "case {say n; n == 0}:");
    let (_, printed_types) = lib.inspect_script(printed_literal.clone().into()).unwrap();
    for source in [&printed_literal, &false_binding] {
        let source = source.replace(
            "case {say n; n == 0}:",
            "case {my ready = {say n; n == 0}; my selected = ready; selected}:",
        );
        let (script, actual) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(actual, printed_types);
        let mut output = Vec::new();
        assert_eq!(script.run(&mut output, 256).unwrap(), expected);
        assert_eq!(output, stdout);
    }
    let positive_with_local =
        positive_binding.replace("case n > 0:", "case {my ready = n > 0; say n; ready}:");
    let (script, actual) = lib.inspect_script(positive_with_local.into()).unwrap();
    let mut output = Vec::new();
    assert_eq!(actual, printed_types);
    assert_eq!(script.run(&mut output, 256).unwrap(), expected);
    assert_eq!(output, stdout);

    for (subject, cause) in [
        ("{my f = n == 0; f}", Cause::Unsupported(K::CallTail)),
        (
            "{my ready = n == 0; my ready = ready; ready}",
            Cause::Unsupported(K::CallTail),
        ),
        (
            "{my $ready = 0; $ready == n}",
            Cause::Unsupported(K::CallTail),
        ),
        ("{my ready = 0; ready}", Cause::InconsistentTypes),
    ] {
        let source = literal.replace("case n == 0:", &format!("case {subject}:"));
        let issue = lib.inspect_script(source.into()).err().unwrap();
        assert_eq!(issue.cause, cause, "{subject}");
    }
    let (script, actual) = lib.inspect_script(positive_binding.into()).unwrap();
    assert_eq!(actual, types);
    assert_eq!(script.run(&mut vec![], 256).unwrap(), expected);

    let error = lib
        .inspect_script("case 7: true -> 1, other -> other".into())
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::InconsistentTypes);
}

#[test]
fn recursion_from_inside_a_callback_restores_each_saved_argument() {
    let src = format!(
        r#"{NUMBERED}our a(n: int, h) = run(n, h (\() -> ask::get()))
our loop(m: int): int = if m == 0: 0 else: a(m, \x -> loop(m - 1) * 10 + x())
loop 3"#
    );
    assert_eq!(roots(&src), ["123"]);
}

#[test]
fn mutable_reads_keep_the_selected_function_and_its_permission_window() {
    assert_eq!(roots("{my seven() = 7; my $r = seven; $r()}"), ["7"]);
    assert_eq!(
        roots("my zero() = 0\nmy seven() = 7\n{my $r = zero; my f = $r; &r = seven; (f(), $r())}"),
        ["(0, 7)"]
    );
    let src = format!(
        r#"{NUMBERED}our inner f = {{
    my $r = f
    run(1, $r() * 10 + ask::get())
}}
run(9, inner (\() -> ask::get()))"#
    );
    assert_eq!(roots(&src), ["91"]);
    let bad = src.replace(
        r"run(9, inner (\() -> ask::get()))",
        r"inner (\() -> ask::get())",
    );
    assert!(matches!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap()
            .cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn a_unit_operation_is_a_value_until_applied() {
    check(
        "act ask:\n    our get: () -> int\nour app f = f ask::get\nour c = ask::get",
        &[
            ("app", "((() -> [ask] int) -> ['e] 'a) -> ['e] 'a"),
            ("c", "() -> [ask] int"),
        ],
    );
}

#[test]
fn two_arrow_inputs_restore_the_outer_callback_protection() {
    check(
        r"act ask:
    our get: () -> int
act log:
    our get: () -> int
my run(x:[_] _) = catch x:
    ask::get(), k -> run(k 30)
    log::get(), k -> run(k 40)
    v -> v
my expose (f: _ -> [_] _) = run(f 0)
my read i = ask::get() * 100 + log::get()
my hidden q = q expose
my named (q: _ -> [ask] _) = q expose
my other (q: _ -> [log] _) = q expose
my both (q: _ -> [_] _) = q expose
my dynamic (q: _ -> [ask] _) f = q f
my partial (f: _ -> [log] _) = run(f 0)
our denied() = hidden (\x -> x read)
our first() = named (\x -> x read)
our indirect() = dynamic (\x -> x read) expose
our disjoint() = dynamic (\x -> x read) partial
our delayed() = named (\x -> \i -> x read) 0
our second() = other (\x -> x (\i -> ask::get() * 100 + log::get()))
our allowed() = both (\x -> x read)
our returned() = (hidden (\x -> x)) read
our used_and_returned() = (hidden (\x -> { my v = x read; x })) (\i -> 0)",
        &[
            ("denied", "() -> [ask, log] int"),
            ("first", "() -> [log] int"),
            ("indirect", "() -> [log] int"),
            ("disjoint", "() -> [ask, log] int"),
            ("delayed", "() -> [log] int"),
            ("second", "() -> [ask] int"),
            ("allowed", "() -> int"),
            ("returned", "() -> int"),
            ("used_and_returned", "() -> [ask, log] int"),
        ],
    );
}

#[test]
fn two_arrow_inputs_recur_through_domains_and_called_results() {
    check(
        r"act ask:
    our get: () -> int
my expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> 30
my read i = ask::get()
my g (x: _ -> [_] _) = x expose
my h q = q g
my inner (q: _ -> [_] _) = q (\x -> x expose)
my later q = q 0 0 expose
my pass q = q 0
my call q = \i -> q 0 i
our nested() = h (\a -> a (\b -> b read))
our inside() = inner (\a -> a (\b -> b read))
our local() = (\x -> x expose) (\b -> b read)
our curried() = later (\i -> \j -> \b -> b read)
our outside() = pass (\i -> \b -> b read) expose
our called() = call (\i -> \b -> b read) expose",
        &[
            ("nested", "() -> [ask] int"),
            ("inside", "() -> [ask] int"),
            ("local", "() -> [ask] int"),
            ("curried", "() -> [ask] int"),
            ("outside", "() -> int"),
            ("called", "() -> [ask] int"),
        ],
    );
}

#[test]
fn two_arrow_inputs_follow_the_argument_through_products_and_substitution() {
    check(
        r"act ask:
    our get: () -> int
my expose (f: _ -> [_] _) = catch (f()): ask::get(), k -> 30
my through_record r = r.f expose
my through_tuple r = {my (f,n) = r; f expose}
my apply c q = c q
my relay (q: _ -> [_] _) = q expose
my id x = x
my before_return (c: _ -> [_] _) q = c q expose
my project r = r.f
our field() = through_record {f:\b -> b ask::get,}
our pair() = through_tuple ((\b -> b ask::get),0)
our late() = apply relay (\b -> b ask::get)
our alias() = before_return id (\b -> b ask::get)
our local() = (\x -> (\z -> z) x expose) (\b -> b ask::get)
our returned() = (project {f:\b -> b ask::get,}) expose
our after() = ((\x -> id x) (\b -> b ask::get)) expose",
        &[
            ("field", "() -> [ask] int"),
            ("pair", "() -> [ask] int"),
            ("late", "() -> [ask] int"),
            ("alias", "() -> [ask] int"),
            ("local", "() -> [ask] int"),
            ("returned", "() -> int"),
            ("after", "() -> int"),
        ],
    );
}

#[test]
fn inline_recursive_wrapper_keeps_initializers_in_the_calling_frame() {
    let src = r#"our go(n: int, f: () -> int): int = if n == 0: f() else:
    my unused = { say: n; n }
    go(n - 1, \() -> f() * 10 + n)
go(3, \() -> 7)"#;
    let mut stdout = Vec::new();
    assert_eq!(compile(src).run(&mut stdout, 512).unwrap(), ["7321"]);
    assert_eq!(String::from_utf8(stdout).unwrap(), "3\n2\n1\n");
}

#[test]
fn named_recursive_wrapper_keeps_initializers_in_the_calling_frame() {
    let src = r#"our go(n: int, f: () -> int): int = if n == 0: f() else:
    my first = { say: n; n }
    my second = { say: first + 10; first }
    my wrap() = f() * 10 + n
    go(n - 1, wrap)
go(3, \() -> 7)"#;
    check(
        src.split_once("\ngo(3").unwrap().0,
        &[("go", "int -> (() -> ['e] int) -> ['e, out] int")],
    );
    let mut stdout = Vec::new();
    assert_eq!(compile(src).run(&mut stdout, 512).unwrap(), ["7321"]);
    assert_eq!(String::from_utf8(stdout).unwrap(), "3\n13\n2\n12\n1\n11\n");
}

#[test]
fn recursive_wrappers_capture_the_current_scalar_alias() {
    for wrapper in [
        r"    go(n - 1, \() -> f() * 10 + saved)",
        r"    my wrap() = f() * 10 + saved
    go(n - 1, wrap)",
    ] {
        let body = format!(
            "our go(n: int, f: () -> int): int = if n == 0: f() else:\n    my saved = n\n{wrapper}"
        );
        check(&body, &[("go", "int -> (() -> ['e] int) -> ['e] int")]);
        let mut stdout = Vec::new();
        let src = format!("my saved = 99\n{body}\ngo(3, \\() -> 7)\ngo(2, \\() -> 4)");
        assert_eq!(
            compile(&src).run(&mut stdout, 512).unwrap(),
            ["7321", "421"]
        );
        assert!(stdout.is_empty());
    }
}

#[test]
fn recursive_wrappers_capture_the_evaluated_scalar_local() {
    for wrapper in [
        r"    go(n - 1, \() -> f() * 10 + saved)",
        r"    my wrap() = f() * 10 + saved
    go(n - 1, wrap)",
    ] {
        let src = format!(
            "my saved = 99\nour go(n: int, f: () -> int): int = if n == 0: f() else:\n    my saved = {{ say: n; n + 1 }}\n{wrapper}\n(go(3, \\() -> 7), go(2, \\() -> 4), go(0, \\() -> saved))"
        );
        let mut stdout = Vec::new();
        assert_eq!(
            compile(&src).run(&mut stdout, 512).unwrap(),
            ["(7432, 432, 99)"]
        );
        assert_eq!(stdout, b"3\n2\n1\n2\n1\n");
    }
}
