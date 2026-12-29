#![cfg(feature = "syntax")]
//! A named container must keep the complete callback result and its
//! operation bound, including when the caller is inferred before any call.
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::Host};

const PROGRAM: &str = r#"
struct node { tag:str, body:str }
struct store { cb: () -> [ask] node }
struct doc { label:str, hooks:store }
act ask:
    pub get: () -> str
our make_node () = node {tag:"ok", body:ask::get()}
our save () = doc {label:"test", hooks:store {cb:make_node}}
our load (d:doc) = d.hooks.cb()
our read (d:doc) = (d.label, d.hooks.cb().body)
"#;

#[test]
fn a_callback_in_a_nested_field_retains_its_latent_row_and_nominal_answer() {
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib.inspect_script(PROGRAM.into()).unwrap();
    for (name, expected) in [
        ("make_node", "() -> [ask] node"),
        ("save", "() -> doc"),
        ("load", "doc -> [ask] node"),
        ("read", "doc -> [ask] (str, str)"),
    ] {
        assert!(
            types
                .iter()
                .any(|(n, ty)| n == name && ty.as_deref() == Some(expected)),
            "{types:?}"
        );
    }
    let text = format!(
        r#"{PROGRAM}
my d = save()
catch read d:
    ask::get(), k -> k "answer"
    value -> value"#
    );
    let result = lib
        .compile_script(text.into())
        .unwrap()
        .run_with_host(&mut Vec::new(), 100, Host::Unsupported)
        .unwrap();
    assert_eq!(result, [r#"("test", "answer")"#]);
}

#[test]
fn mismatches_are_rejected_in_the_definition_even_if_nothing_calls_it() {
    let lib = Prelude::standard().unwrap();
    let unused = PROGRAM.split("our load").next().unwrap();
    for (annotation, cause) in [
        ("() -> [] node", Cause::UndeclaredEffect("ask".into())),
        ("() -> [ask] str", Cause::InconsistentTypes),
        ("() -> [ask] other", Cause::InconsistentTypes),
    ] {
        let src = format!(
            "struct other {{ tag:str, body:str }}\n{}",
            unused.replace("() -> [ask] node", annotation)
        );
        let issue = lib.inspect_script(src.into()).err().unwrap();
        assert_eq!(issue.cause, cause, "{annotation}");
    }
    let pure = PROGRAM.replace("our load (d:doc)", "our load (d:doc): [] node");
    assert!(
        matches!(lib.inspect_script(pure.into()), Err(e) if matches!(e.cause, Cause::InconsistentTypes))
    );
}

#[test]
fn a_parenthesized_return_type_is_independent_of_the_selected_operation_row() {
    let source = r#"act red:
    pub get: () -> ()
act blue:
    pub get: () -> ()
struct store { x: () -> [red] (), y: () -> [blue] () }
my f () = red::get()
my g () = blue::get()
our one () =
    my s = store {y:g, x:f}
    s.x()
our two () =
    my s = store {x:f, y:g}
    s.y()"#;
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(types[0].1.as_deref(), Some("() -> [red] ()"));
    assert_eq!(types[1].1.as_deref(), Some("() -> [blue] ()"));
}
