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

#[test]
fn standard_nondet_matches_the_original_cli_and_playground_sources() {
    let script = compile(include_str!("../../../examples/05_undet_all.yu")).unwrap();
    for _ in 0..2 {
        let mut bytes = Vec::new();
        let roots = script.run(&mut bytes, 256).unwrap();
        assert!(bytes.is_empty());
        assert_eq!(roots, ["[5, 6, 7, 6, 7, 8, 7, 8, 9]"]);
    }
    assert_eq!(
        output(include_str!(
            "../../../web/playground/examples/yulang2-nondet-list.yu"
        )),
        "[5, 6, 7, 6, 7, 8, 7, 8, 9]\n"
    );
}

#[test]
fn collection_preserves_repetition_and_rejection_for_different_element_types() {
    let src = r#"say: (each []).list
say: (each [true, false, true]).list
say: nondet::list(each ["hello", "world"])
say: {my x = each 1..5; guard: x > 2; x}.list
say: {my x = each 1..5; guard: x > 6; x}.list"#;
    assert_eq!(
        output(src),
        "[]\n[true, false, true]\n[hello, world]\n[3, 4, 5]\n[]\n"
    );
    assert!(matches!(
        compile("say: each 1..3").err().unwrap().cause,
        Cause::Unhandled(_)
    ));
    assert_eq!(
        compile("say: 3.list").err().unwrap().cause,
        Cause::Unknown("list".into())
    );
}

#[test]
fn ranges_in_both_ml_arguments_reach_the_same_nondet_handler() {
    let sums: Vec<_> = (1..=20)
        .flat_map(|x| (1..=20).map(move |y| x + y))
        .collect();
    let expected = format!("{sums:?}\n");
    for src in [
        "(each 1..20 + each 1..20).list.say",
        "(each(1..20) + each(1..20)).list.say",
    ] {
        assert_eq!(output(src), expected, "{src}");
    }
    assert_eq!(output("(1 + each 1..<4).list.say"), "[2, 3, 4]\n");
}

#[test]
fn local_homonyms_do_not_rebind_paths_inside_the_library() {
    let src = r#"act nondet:
    our branch: () -> str
say: (std::control::nondet::each [1, 3]).list
say: catch nondet::branch(): nondet::branch(), k -> k "ok"
my each x = x + 1
say: each 41"#;
    assert_eq!(output(src), "[1, 3]\nok\n42\n");
    // The unqualified forward reference is to the local arithmetic function.
    let unqualified = src.replace("std::control::nondet::each", "each");
    assert!(matches!(
        compile(&unqualified).err().unwrap().cause,
        Cause::InconsistentTypes
    ));
}

#[test]
fn an_explicit_import_works_without_the_implicit_one() {
    let text =
        include_str!("../../../lib/std/prelude.yu").replace("pub use std::control::nondet::*", "");
    let p = Prelude::load(text.into()).unwrap();
    assert!(p.compile_script("(each [1]).list".into()).is_err());
    let src = include_str!("../../../examples/05_undet_all.yu");
    let code = p.compile_script(src.into()).unwrap();
    assert_eq!(
        code.run(&mut Vec::new(), 256).unwrap(),
        ["[5, 6, 7, 6, 7, 8, 7, 8, 9]"]
    );
}

#[test]
fn receiver_lambdas_select_fields_call_methods_and_capture_outer_arguments() {
    let source = r#"my xs = [{name:"Aya", tones:[{step:12,}]}, {name:"K", tones:[{step:7,}]}]
say: xs.map: \.name
say: xs.map: \.tones[0].step
my x = 4
say: [1, 3].map(\.add(x))
say: [1, 3].map(\.show).join(" ")
say: [[1],[2]].map(\.map(\.add(x)))
say: [{get:\() -> 42,}].map: \.get()
say: [{get:42,}].map: \.get"#;
    assert_eq!(
        output(source),
        "[Aya, K]\n[12, 7]\n[5, 7]\n1 3\n[[5], [6]]\n[42]\n[42]\n"
    );
}
