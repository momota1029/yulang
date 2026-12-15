#![cfg(feature = "syntax")]
//! §5.1. Local type variables belong to one send, including callback arguments.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> Vec<String> {
    let script = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    script.run(&mut Vec::new(), 32).unwrap()
}

#[test]
fn single_callback_must_accept_unit_and_return_the_declared_value() {
    let src = r#"act observe:
    our ask: (() -> [_] bool) -> bool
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
fn product_callbacks_share_the_operation_local_type() {
    let src = r#"act observe:
    our inspect: (
        () -> ['first] 'item,
        () -> ['second] 'item,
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
    our test: (() -> ['e] 'a, 'a -> bool) -> bool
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
fn absent_send_does_not_force_a_callback() {
    let src = r#"act observe:
    our ask: (() -> [_] bool) -> bool
my handle(a:[observe] _) = catch a:
    observe::ask f, k -> k (f())
handle false"#;
    assert_eq!(run(src), ["false"]);
}

#[test]
fn latent_permissions_govern_new_handlers_at_invocation() {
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
    assert_eq!(run(src), ["9"]);
    assert_eq!(run(&src.replace("['e]", "[_]")), ["3"]);
}

#[test]
fn invocation_applies_the_declared_result_conversion() {
    let src = r#"act read:
    our sample: (() -> [_] float) -> float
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
fn generalized_senders_and_handlers_preserve_the_forced_row() {
    let source = r#"act query:
    our get: () -> int
act observe:
    our ask: (() -> [_] int) -> int
pub send () = observe::ask (\_ -> query::get())
pub handle(a:[observe] _) = catch a:
    observe::ask f, _ -> f()
pub check () = handle (send())"#;
    check_row(source, "() -> [query] int");
    check_row(&source.replace("_ -> f()", "_ -> 2"), "() -> int");
    let calls = source.replace(
        "pub check",
        "pub plain () = handle (observe::ask (\\_ -> 4))\npub check",
    );
    let calls = format!(
        "{calls}\nmy outer(a:[query] _) = catch a: query::get(), _ -> 9\nplain()\nouter (check())"
    );
    assert_eq!(run(&calls), ["4", "9"]);
    let pure = source.replace("pub check () =", "pub check (): [] int =");
    assert_eq!(
        compile(&pure).err().unwrap().cause,
        Cause::InconsistentTypes
    );
    let param = source
        .replace(
            "send () = observe::ask (\\_ -> query::get())",
            "send f = observe::ask f",
        )
        .replace("handle (send())", "handle (send (\\_ -> query::get()))");
    check_row(&param, "() -> [query] int");
}

#[test]
fn each_arrow_in_a_packet_has_its_own_row_unless_the_signature_shares_it() {
    let src = r#"act query:
    our get: () -> int
act observe:
    our ask: (() -> ['a] int, () -> ['b] int) -> int
pub send () = observe::ask (\_ -> query::get(), \_ -> 2)
pub handle(a:[observe] _) = catch a:
    observe::ask (f, g), _ -> g()
pub check () = handle (send())"#;
    check_row(src, "() -> int");
    check_row(&src.replace("g()", "f()"), "() -> [query] int");
    check_row(&src.replace("['b]", "['a]"), "() -> [query] int");
}

#[test]
fn a_nested_request_reopens_the_callbacks_it_carries() {
    let src = r#"act query:
    our get: () -> int
act observe:
    our ask: (() -> [_] int) -> int
act outer:
    our inspect: (() -> [_] int) -> int
pub send () = outer::inspect (\_ -> observe::ask (\_ -> query::get()))
pub handle(a:[observe] _) = catch a:
    observe::ask f, _ -> f()
pub check () = handle (catch send(): outer::inspect f, _ -> f())"#;
    check_row(src, "() -> [query] int");
    let local = src.replace(
        "catch send():",
        "catch outer::inspect (\\_ -> observe::ask (\\_ -> query::get())):",
    );
    check_row(&local, "() -> [query] int");
}

#[test]
fn the_callback_permission_also_controls_subtraction_in_the_row_graph() {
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
        check_row(program, "() -> [query] int");
        check_row(&program.replace("['e]", "[_]"), "() -> int");
    }
}
