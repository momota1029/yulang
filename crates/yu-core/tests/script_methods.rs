#![cfg(feature = "syntax")]
//! §5.8a on the normal script route, including handler code and I/O.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

const P: &str = "act p:
    our run(x: [p] _) = catch x:
        get(), k -> p::run(k 10)
        put a, k -> p::run(k ())
        v -> v
    our get: () -> int
    our put: int -> ()
";
const Q: &str = "act q:
    our get: () -> int
    our run(x: [q] _) = catch x:
        get(), k -> q::run(k 32)
        v -> v
";

fn compile(source: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(source.into())
}

fn output(source: &str) -> String {
    let script = compile(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
    let mut bytes = Vec::new();
    script.run(&mut bytes, 256).unwrap();
    String::from_utf8(bytes).unwrap()
}

#[test]
fn several_operations_one_parent_one_evaluation() {
    let src = format!("{P}{{p::put 2; say 7; p::get() + p::get()}}.run.say");
    assert_eq!(output(&src), "7\n20\n");
    // Explicit paths need no evidence from the receiver.
    assert_eq!(output(&format!("{P}p::run(42).say")), "42\n");
}

#[test]
fn only_the_remaining_row_is_in_scope() {
    for receiver in ["42", "p::get().run", "{p::run(p::get()); 1}"] {
        let src = format!("{P}{receiver}.run.say");
        let error = compile(&src).err().unwrap();
        assert_eq!(error.cause, Cause::Unknown("run".into()));
        assert_eq!(&src[error.range], ".run");
    }
    let src = format!("{P}{Q}(q::run(q::get()) + p::get()).run.say");
    assert_eq!(output(&src), "42\n");
}

#[test]
fn ambiguity_is_independent_of_declaration_and_evaluation_order() {
    for (a, b) in [(P, Q), (Q, P)] {
        for receiver in ["p::get() + q::get()", "q::get() + p::get()"] {
            let src = format!("{a}{b}({receiver}).run.say");
            let error = compile(&src).err().unwrap();
            assert_eq!(error.cause, Cause::Ambiguous("run".into()));
            assert_eq!(&src[error.range], ".run");
        }
    }
}

#[test]
fn hidden_callback_can_only_reach_its_outer_handler() {
    let src = |arg: &str, action: &str| {
        format!("{P}{Q}my inner {arg} = ({action}).run\nsay: q::run(inner(\\() -> q::get()))")
    };
    assert_eq!(output(&src("f", "f() + p::get()")), "42\n");
    assert_eq!(
        compile(&src("f", "f()")).err().unwrap().cause,
        Cause::Unknown("run".into())
    );
    let visible = src("(f: () -> [q] int)", "f() + p::get()");
    assert_eq!(
        compile(&visible).err().unwrap().cause,
        Cause::Ambiguous("run".into())
    );
}

#[test]
fn effects_of_an_arm_are_candidates_of_the_next_dot() {
    let src = format!(
        "{P}act r:
    our start: () -> int
    our send(x: [r] _) = catch x:
        start(), k -> k (p::get())
        v -> v
r::start().send.run.say"
    );
    assert_eq!(output(&src), "10\n");
}

#[test]
fn field_and_attached_method_leave_the_request_for_the_enclosing_handler() {
    let src = format!(
        "{P}struct box {{ x: int }} with:
    our b.run = b.x
say: p::run({{p::put 2; box {{ x: 42 }}}}.run)
say: p::run({{p::put 3; {{ run: 43, }}}}.run)"
    );
    assert_eq!(output(&src), "42\n43\n");
    let unhandled = format!("{P}say: {{p::put 2; {{ run: 1, }}}}.run");
    assert!(matches!(
        compile(&unhandled).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn permissions_and_duplicate_operation_names_are_checked_before_selection() {
    let denied = format!(
        "{P}act q:
    our run(x: [p] _) = catch x:
        q::get(), k -> k 3
    our get: () -> int
say 42"
    );
    assert_eq!(compile(&denied).err().unwrap().cause, Cause::InvalidHandler);
    let duplicate = format!("{P}    our run: () -> bool\nsay 0");
    assert_eq!(
        compile(&duplicate).err().unwrap().cause,
        Cause::Duplicate("run".into())
    );
}
