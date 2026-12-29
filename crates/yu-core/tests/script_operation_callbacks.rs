#![cfg(feature = "syntax")]
//! §5.1. Operation-local types and callback rows cannot escape the arm.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> Vec<String> {
    let script = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    script.run(&mut Vec::new(), 32).unwrap()
}

fn reject(src: &str) {
    reject_with(src, Cause::InconsistentTypes);
}

fn reject_effect(src: &str, name: &str) {
    reject_with(src, Cause::UndeclaredEffect(name.into()));
}

fn reject_with(src: &str, cause: Cause) {
    let Some(err) = compile(src).err() else {
        panic!("expected a type error for {src}");
    };
    assert_eq!(err.cause, cause, "{src}");
}

const UNIT_OPERATION: &str = "act ask:\n    our get: () -> int\n";

#[test]
fn a_unit_operation_name_is_a_function_until_applied() {
    let src = format!(
        "{UNIT_OPERATION}our c = ask::get\nour app f = f ask::get\nour eager f = f (ask::get())\nmy ignore f = 7\nignore ask::get\ncatch c(): ask::get(), k -> k 4"
    );
    let program = compile(&src).unwrap();
    let types = program.schemes();
    for (name, expected) in [
        ("c", "() -> [ask] int"),
        ("app", "((() -> [ask] int) -> ['e] 'a) -> ['e] 'a"),
        ("eager", "(int -> ['e] 'a) -> ['e, ask] 'a"),
    ] {
        let (_, ty) = types.iter().find(|(n, _)| n == name).unwrap();
        assert_eq!(ty.to_string(), expected);
    }
    assert_eq!(program.run(&mut Vec::new(), 32).unwrap(), ["7", "4"]);

    let unhandled = format!("{UNIT_OPERATION}our c = ask::get\nc()");
    assert!(matches!(
        compile(&unhandled).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn passing_a_unit_operation_matches_the_explicit_callback_boundary() {
    for (param, expected) in [(" f", "2"), ("(f: () -> [ask] int)", "1")] {
        for actual in ["ask::get", r"(\() -> ask::get())"] {
            let src = format!(
                "{UNIT_OPERATION}my inner{param} = catch f(): ask::get(), k -> k 1\ncatch inner {actual}: ask::get(), k -> k 2"
            );
            assert_eq!(run(&src), [expected]);
        }
    }
}

#[test]
fn single_callback_must_accept_unit_and_return_the_declared_value() {
    let src = r#"act observe:
    our ask: (() -> bool) -> bool
my handle(a:[observe] _) = catch a:
    observe::ask f, k -> k (f())
handle (observe::ask (\_ -> true))"#;
    assert_eq!(run(src), ["true"]);
    for value in ["1", "\\_ -> 2"] {
        let wrong = src.replace("\\_ -> true", value);
        assert_eq!(
            compile(&wrong).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn singleton_callback_payload_is_a_tuple_not_the_function() {
    let src = r#"act observe:
    our ask: (() -> int,) -> int
pub send(n:int) = observe::ask ((\() -> n),)
my handle(a:[observe] _) = catch a:
    observe::ask (f,), k -> k (f() + 1)
handle (send 7)
handle (send 30)"#;
    let script = compile(src).unwrap();
    let (_, ty) = script.schemes().iter().find(|(n, _)| n == "send").unwrap();
    assert_eq!(ty.to_string(), "int -> [observe] int");
    assert_eq!(script.run(&mut Vec::new(), 32).unwrap(), ["8", "31"]);

    let bare = src
        .replace(r"((\() -> n),)", r"(\() -> n)")
        .replace("(f,),", "f,");
    reject(&bare);
    assert_eq!(run(&bare.replace("int,) ->", "int) ->")), ["8", "31"]);
    reject(&src.replace("-> n),", "-> true),"));
}

#[test]
fn a_singleton_callback_tuple_keeps_the_local_row_abstract() {
    let src = r#"act observe:
    our ask: (() -> ['e] int,) -> int
my handle(a:[observe] _) = catch a:
    observe::ask (f,), k -> k (f())
handle (observe::ask ((\() -> 7),))"#;
    reject(src);
    assert_eq!(run(&src.replace("k (f())", "k 5")), ["5"]);
}

#[test]
fn product_callbacks_share_the_operation_local_type() {
    let src = r#"act observe:
    our inspect: (
        () -> [] 'item,
        () -> [] 'item,
        'item -> 'item -> bool,
        'item -> str,
    ) -> bool
my handle(a:[observe] _) = catch a:
    observe::inspect (left,right,same,display), k -> k (same (left()) (right()))
handle (observe::inspect (\_ -> 4, \_ -> 4, \x -> \y -> x == y, \x -> "ok"))"#;
    assert_eq!(run(src), ["true"]);
}

#[test]
fn unchecked_callback_bodies_cannot_hide_in_unused_payloads() {
    let src = r#"act inspect:
    our test: (() -> ['e] 'a, 'a -> bool) -> bool
my skipped(a:[inspect] _) = catch a:
    inspect::test (_, _), k -> k false
skipped (inspect::test (\_ -> 4, \x -> x))"#;
    assert_eq!(compile(src).err().unwrap().cause, Cause::InconsistentTypes);
    let valid = src.replace("-> x))", "-> true))");
    assert_eq!(run(&valid), ["false"]);
    let wrong = valid.replace("-> true))", "-> 42))");
    assert_eq!(
        compile(&wrong).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn handler_may_pass_the_abstract_value_but_must_not_choose_its_type() {
    let src = r#"act inspect:
    our test: (() -> [] 'a, 'a -> bool) -> bool
my check(a:[inspect] _) = catch a:
    inspect::test (make, accept), k -> k (accept (make()))
check (inspect::test (\_ -> 4, \x -> true))"#;
    assert_eq!(run(src), ["true"]);
    let wrong = src.replace("accept (make())", "accept 1");
    assert_eq!(
        compile(&wrong).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn separate_sends_choose_their_own_callback_type() {
    let src = r#"act trace:
    our evaluate: ('value, 'value -> bool) -> bool
my run(a:[trace] _) = catch a:
    trace::evaluate (x, f), k -> k (f x)
say (run (trace::evaluate (1, \x -> x == 1)))
run (trace::evaluate (false, \x -> x))"#;
    assert_eq!(run(src).last().unwrap(), "false");
    let wrong = src.replace("(false,", "(1,");
    assert_eq!(
        compile(&wrong).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn an_absent_send_does_not_excuse_an_escaping_row() {
    let src = r#"act observe:
    our ask: (() -> [_] bool) -> bool
my handle(a:[observe] _) = catch a:
    observe::ask f, k -> k (f())
handle false"#;
    reject(src);
    assert_eq!(run(&src.replace("[_]", "[]")), ["false"]);
}

#[test]
fn a_handler_for_one_key_cannot_close_an_abstract_row() {
    let src = r#"act query:
    our get: () -> int
act observe:
    our ask: (() -> ['e] int) -> int
my inner(a:[query] _) = catch a:
    query::get(), k -> k 3
my outer(a:[query] _) = catch a:
    query::get(), k -> k 9
my handle(a:[observe] _) = catch a:
    observe::ask f, k -> k (inner (f()))
outer (handle (observe::ask (\_ -> query::get())))"#;
    reject(src);
    reject(&src.replace("['e]", "[_]"));
}

#[test]
fn invocation_applies_the_declared_result_conversion() {
    let src = r#"act read:
    our sample: (() -> [] float) -> float
my handle(a:[read] _) = catch a:
    read::sample f, k -> {say (f()); k 3.0}
handle (read::sample (\_ -> 2))"#;
    let script = compile(src).unwrap();
    let mut stdout = Vec::new();
    script.run(&mut stdout, 32).unwrap();
    assert_eq!(stdout, b"2.0\n");
}

fn check_row(src: &str, expected: &str) {
    let script = compile(src).unwrap_or_else(|err| panic!("{src}: {err:?}"));
    let (_, ty) = script
        .schemes()
        .iter()
        .find(|(name, _)| name == "check")
        .unwrap();
    assert_eq!(ty.to_string(), expected, "{src}");
}

#[test]
fn the_handler_must_be_valid_independently_of_its_senders() {
    let source = r#"act query:
    our get: () -> int
act observe:
    our ask: (() -> [_] int) -> int
pub send () = observe::ask (\_ -> query::get())
pub handle(a:[observe] _) = catch a:
    observe::ask f, _ -> f()
pub check () = handle (send())"#;
    let ignored = source.replace("_ -> f()", "_ -> 2");
    check_row(&ignored, "() -> int");
    assert_eq!(run(&format!("{ignored}\ncheck()")), ["2"]);
    reject(source);
    reject(&source.replace("pub check () =", "pub check (): [] int ="));
    reject(&source.replace("query::get()", "4"));
    reject(source.split_once("pub check").unwrap().0);
    let param = source
        .replace(
            "send () = observe::ask (\\_ -> query::get())",
            "send f = observe::ask f",
        )
        .replace("handle (send())", "handle (send (\\_ -> query::get()))");
    reject(&param);
}

#[test]
fn only_the_called_arrow_needs_to_be_pure() {
    let src = r#"act query:
    our get: () -> int
act observe:
    our ask: (() -> ['a] int, () -> [] int) -> int
pub send () = observe::ask (\_ -> query::get(), \_ -> 2)
pub handle(a:[observe] _) = catch a:
    observe::ask (f, g), _ -> g()
pub check () = handle (send())"#;
    check_row(src, "() -> int");
    reject(&src.replace("g()", "f()"));
    reject(&src.replace("[]", "['b]"));
    reject(&src.replace("[]", "['a]"));
}

#[test]
fn a_nested_request_cannot_export_the_outer_row() {
    let src = r#"act query:
    our get: () -> int
act observe:
    our ask: (() -> [_] int) -> int
act outer:
    our inspect: (() -> [_] int) -> int
pub send () = outer::inspect (\_ -> observe::ask (\_ -> query::get()))
pub handle(a:[observe] _) = catch a:
    observe::ask f, _ -> 7
pub check () = handle (catch send(): outer::inspect f, _ -> f())"#;
    reject(src);
    let local = src.replace(
        "catch send():",
        "catch outer::inspect (\\_ -> observe::ask (\\_ -> query::get())):",
    );
    reject(&local);
    check_row(
        &src.replace("inspect f, _ -> f()", "inspect f, _ -> 5"),
        "() -> int",
    );
}

#[test]
fn subtracting_a_known_operation_leaves_the_rest_of_the_local_row() {
    let src = r#"act query:
    our get: () -> int
act observe:
    our ask: (() -> ['e] int) -> int
pub send () = observe::ask (\_ -> query::get())
pub handle(a:[observe] _) = catch a:
    observe::ask f, _ -> (catch f(): query::get(), _ -> 3)
pub check () = handle (send())"#;
    let inline = src.replace(
        "handle (send())",
        "(catch send(): observe::ask f, _ -> (catch f(): query::get(), _ -> 3))",
    );
    for program in [src, &inline] {
        reject(program);
        reject(&program.replace("['e]", "[_]"));
    }
}

#[test]
fn pure_callback_rejects_an_effectful_send_even_when_skipped() {
    let src = r#"act query:
    our get: () -> int
act observe:
    our ask: (() -> [] int) -> int
pub send () = observe::ask (\_ -> query::get())
pub check () = catch send(): observe::ask f, _ -> 3"#;
    reject_effect(src, "query");
    reject_effect(&src.replace("[] ", ""), "query");
    check_row(&src.replace("query::get()", "1"), "() -> int");
    check_row(&src.replace("[]", "[_]"), "() -> int");
}

#[test]
fn a_pure_sender_cannot_instantiate_the_arms_local_row() {
    let src = r#"act observe:
    our ask: (() -> [] int) -> int
my handle(a:[observe] _) = catch a:
    observe::ask f, k -> k (f())
handle (observe::ask (\_ -> 1))"#;
    for body in ["k (f())", "{my call = f; k (call())}"] {
        let pure = src.replace("k (f())", body);
        assert_eq!(run(&pure), ["1"]);
        assert_eq!(run(&pure.replace("[] ", "")), ["1"]);
        reject(&pure.replace("[]", "[_]"));
        reject(&pure.replace("[]", "['e]"));
    }
}

#[test]
fn a_returned_function_cannot_keep_an_operation_local_row() {
    let src = r#"act observe:
    our ask: (() -> [_] int) -> int
pub handle(a:[observe] _) = catch a:
    observe::ask f, _ -> f"#;
    for body in ["f", r"\_ -> f()", "(f, 0)"] {
        let handler = src.replace("_ -> f", &format!("_ -> {body}"));
        reject(&handler);
        reject(&handler.replace("[_]", "['e]"));
        let pure = handler.replace("[_]", "[]");
        compile(&pure).unwrap_or_else(|e| panic!("{pure}: {e:?}"));
    }
}

// §5.1a. Check the parent's argument and the result of invocation separately.
// §7.4b orders both concrete rows by name.
fn check_parent_rows(src: &str) {
    let script = compile(src).unwrap_or_else(|err| panic!("{src}: {err:?}"));
    for (name, expected) in [
        ("send", "bool -> [observe '[log, query]] int"),
        ("check", "bool -> [log, query] int"),
    ] {
        let (_, ty) = script.schemes().iter().find(|(n, _)| n == name).unwrap();
        assert_eq!(ty.to_string(), expected, "{src}\n{name}");
    }
}

#[test]
fn forcing_a_parent_row_joins_requests_without_forcing_unused_arguments() {
    let src = r#"act query:
    our get: () -> int
act log:
    our read: () -> int
act observe 'e:
    our ask: (() -> ['e] int) -> int
pub send b = if b: observe::ask (\_ -> query::get()) else: observe::ask (\_ -> log::read())
pub handle(a:[observe _] _) = catch a:
    observe::ask f, _ -> f()
pub check b = handle (send b)"#;
    check_parent_rows(src);
    let ignored = src.replace("_ -> f()", "_ -> 7");
    check_row(&ignored, "bool -> int");
    assert_eq!(
        run(&format!("{ignored}\ncheck true\ncheck false")),
        ["7", "7"]
    );
    let calls = format!(
        r#"{src}
my answer(a:[log, query] _) = catch a:
    query::get(), _ -> 9
    log::read(), _ -> 5
answer (check true)
answer (check false)"#
    );
    assert_eq!(run(&calls), ["9", "5"]);
}

#[test]
fn different_operations_share_the_same_parent_row_slot() {
    let src = r#"act query:
    our get: () -> int
act log:
    our read: () -> int
act observe 'e:
    our ask: (() -> ['e] int) -> int
    our inspect: (() -> ['e] int) -> int
pub send b = if b: observe::ask (\_ -> query::get()) else: observe::inspect (\_ -> log::read())
pub handle(a:[observe _] _) = catch a:
    observe::ask f, _ -> f()
    observe::inspect g, _ -> 3
pub check b = handle (send b)"#;
    check_parent_rows(src);
    let other = src
        .replace("_ -> f()", "_ -> 3")
        .replace("g, _ -> 3", "g, _ -> g()");
    check_parent_rows(&other);
}

#[test]
fn each_use_of_a_generalized_handler_reopens_its_parent_row() {
    let src = r#"act query:
    our get: () -> int
act observe 'e:
    our ask: (() -> ['e] int) -> int
pub send f = observe::ask f
pub handle(a:[observe _] _) = catch a:
    observe::ask f, _ -> f()
pub check () = handle (send (\_ -> query::get()))
pub plain () = handle (send (\_ -> 4))
plain()"#;
    check_row(src, "() -> [query] int");
    let script = compile(src).unwrap();
    let (_, plain) = script.schemes().iter().find(|(n, _)| n == "plain").unwrap();
    assert_eq!(plain.to_string(), "() -> int");
    assert_eq!(script.run(&mut Vec::new(), 32).unwrap(), ["4"]);
    reject(&src.replace("pub check () =", "pub check (): [] int ="));
}

#[test]
fn nested_parent_rows_reopen_the_request_carried_by_each_callback() {
    let src = r#"act query:
    our get: () -> int
act observe 'e:
    our ask: (() -> ['e] int) -> int
act outer 'e:
    our inspect: (() -> ['e] int) -> int
pub send () = outer::inspect (\_ -> observe::ask (\_ -> query::get()))
pub handle(a:[observe _] _) = catch a:
    observe::ask f, _ -> f()
pub unwrap(a:[outer _] _) = catch a:
    outer::inspect f, _ -> f()
pub check () = handle (unwrap (send()))"#;
    check_row(src, "() -> [query] int");
    check_row(
        &src.replace("ask f, _ -> f()", "ask f, _ -> 4"),
        "() -> int",
    );
    check_row(
        &src.replace("inspect f, _ -> f()", "inspect f, _ -> 4"),
        "() -> int",
    );
}

#[test]
fn the_local_row_cannot_escape_inside_another_parents_argument() {
    let src = r#"act observe:
    our ask: (() -> ['e] int) -> int
act outer 'e:
    our inspect: (() -> ['e] int) -> int
pub handle(a:[observe] _) = catch a:
    observe::ask f, _ -> outer::inspect f"#;
    for body in ["f", r"(\_ -> f())"] {
        let handler = src.replace("inspect f", &format!("inspect {body}"));
        assert!(compile(&handler).is_err(), "{handler}");
        compile(&handler.replace("['e]", "[]")).unwrap();
    }
}

#[test]
fn a_generalized_sender_reopens_the_purity_requirement() {
    use yu_core::effect::infer::Row;
    let src = r#"act query:
    our get: () -> int
act observe:
    our ask: (() -> int) -> int
pub read () = query::get()
pub send f = observe::ask f
pub check () = send (\_ -> 1)"#;
    check_row(src, "() -> [observe] int");
    reject_effect(&src.replace(r"send (\_ -> 1)", "send read"), "query");
    let script = compile(src).unwrap();
    let schemes = script.schemes();
    let row = schemes[0]
        .1
        .activate(&[], &[Row::new()])
        .unwrap()
        .steps
        .remove(0);
    assert!(!row.is_empty());
    let send = &schemes[1].1;
    assert_eq!(send.to_string(), "(() -> int) -> [observe] int");
    assert!(send.activate(&[row], &[Row::new()]).is_none());
    assert!(send.activate(&[Row::new()], &[Row::new()]).is_some());
}

#[test]
fn a_parent_parameter_cannot_be_both_a_value_and_a_row() {
    let a = "our ask: (() -> ['e] int) -> int";
    let b = "our put: 'e -> ()";
    for ops in [format!("{a}\n    {b}"), format!("{b}\n    {a}")] {
        reject(&format!("act observe 'e:\n    {ops}\n()"));
    }
}

#[test]
fn a_self_referential_row_binds_its_name() {
    let src = r#"act observe 'e:
    our ask: (() -> ['e] int) -> int
pub check () = observe::ask (\_ -> check())"#;
    check_row(src, "() -> [observe 'e] as 'e int");
}

#[test]
fn a_recursive_argument_closes_inside_the_parentheses() {
    let src = r#"act query:
    our get: () -> int
act observe 'e:
    our ask: (() -> ['e] int) -> int
pub check () = observe::ask (\_ -> if true: query::get() else: check())"#;
    check_row(src, "() -> [observe([observe 'e, query] as 'e)] int");
}

#[test]
fn merged_callback_rows_bind_their_common_recurrence() {
    for op in ["ask", "inspect"] {
        let src = format!(
            r"act observe 'e:
    our ask: (() -> ['e] int) -> int
    our inspect: (() -> ['e] int) -> int
pub check () = if true: observe::ask (\_ -> check()) else: observe::{op} (\_ -> check())"
        );
        check_row(&src, "() -> [observe 'e] as 'e int");
    }
}

#[test]
fn merged_callback_rows_keep_extra_operations_inside_the_binder() {
    let src = r#"act query:
    our get: () -> int
act observe 'e:
    our ask: (() -> ['e] int) -> int
pub check () = if true: observe::ask (\_ -> check()) else: observe::ask (\_ -> query::get())"#;
    check_row(src, "() -> [observe([observe 'e, query] as 'e)] int");
}

#[test]
fn finite_callback_rows_retain_the_innermost_request() {
    let mut src = String::from(
        "act query:
    our get: () -> int
act observe 'e:
    our ask: (() -> ['e] int) -> int
my f0 () = query::get()\n",
    );
    let mut row = "[query]".to_owned();
    for i in 0..32 {
        src.push_str(&format!("my f{} () = observe::ask f{i}\n", i + 1));
        row = format!("[observe '{row}]");
    }
    src.push_str("pub check () = f32()");
    check_row(&src, &format!("() -> {row} int"));
}

#[test]
fn merged_callback_rows_distinguish_the_ambient_row_from_the_recursive_one() {
    let recursive = r"observe::ask (\_ -> check g)";
    let ambient = "observe::ask g";
    for (yes, no) in [(recursive, ambient), (ambient, recursive)] {
        let src = format!(
            "act observe 'e:
    our ask: (() -> ['e] int) -> int
pub check g = if true: {yes} else: {no}"
        );
        check_row(
            &src,
            "(() -> ['e] int) -> [observe(['e, observe 'e1] as 'e1)] int",
        );
    }
}
