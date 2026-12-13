#![cfg(feature = "syntax")]

use yu_core::{
    effect::nominal::{
        Key,
        syntax::{Cause, Prelude},
    },
    fatal::Exit,
    interval::Base,
    recursive::branch::{Consumer, Outcome, Union, Value},
};

const INT: Union = Union::atom(Base::Int);
const STR: Union = Union::atom(Base::Str);

fn compile(src: &str) -> Consumer {
    Prelude::standard()
        .unwrap()
        .compile_consumer(src.into())
        .unwrap()
}

fn num(n: i32) -> Value {
    Value::Num(n.into())
}
fn text(t: &str) -> Value {
    Value::Text(t.into())
}

#[test]
fn one_library_many_instantiations_including_an_absent_parameter() {
    let get = compile("my get v = case v: nil -> 0, just x -> x\nget");
    assert_eq!(get.projections(), 2);
    let ints = get.bind(&[INT]).unwrap();
    let strs = get.bind(&[STR]).unwrap();
    let empty = get.bind(&[Union::NEVER]).unwrap();
    assert_eq!(ints.scalar(), Some(INT));
    assert_eq!(strs.scalar(), Some(INT.join(STR)));
    assert_eq!(empty.scalar(), Some(INT));
    assert!(get.bind(&[]).is_none());
    let some = Key { owner: 0, tag: 1 };
    let nil = Key { owner: 0, tag: 0 };
    assert_eq!(
        ints.run(some, Some(num(5)), 1),
        Some(Exit::Return(Outcome::Value(num(5))))
    );
    assert_eq!(
        strs.run(some, Some(text("a")), 1),
        Some(Exit::Return(Outcome::Value(text("a"))))
    );
    assert_eq!(
        empty.run(nil, None, 1),
        Some(Exit::Return(Outcome::Value(num(0))))
    );
    assert_eq!(strs.run(some, Some(num(1)), 1), None);
    assert_eq!(empty.run(some, Some(num(1)), 1), None);
    assert_eq!(ints.run(some, None, 1), None);
    assert_eq!(ints.run(nil, Some(Value::Bit(false)), 1), None);
    assert_eq!(ints.run(Key { owner: 1, tag: 1 }, Some(num(1)), 1), None);
    assert_eq!(ints.run(Key { owner: 0, tag: 2 }, None, 1), None);
}

#[test]
fn two_inputs_flow_into_different_return_columns() {
    let swap = compile("my swap v = case v: ok x -> err x, err x -> ok x\nswap");
    let instance = swap.bind(&[INT, STR]).unwrap();
    assert_eq!(instance.result_type(), "result str int");
    assert_eq!(swap.projections(), 6);
    assert_eq!(
        instance.run(Key { owner: 1, tag: 0 }, Some(num(42)), 1),
        Some(Exit::Return(Outcome::Tagged {
            key: Key { owner: 1, tag: 1 },
            name: "result::err".into(),
            payload: Some(num(42)),
        }))
    );
}

#[test]
fn shared_parameters_and_shadowed_arms_are_checked_even_when_not_selected() {
    let get = compile(
        "enum both 'a = left 'a | right 'a
my get v = case v: both::left x -> x, both::right n -> n + 1, both::left n -> n + 2
get",
    );
    let key = Key {
        owner: get.layout().owner,
        tag: 0,
    };
    assert_eq!(get.projections(), 3);
    assert!(get.bind(&[INT.join(STR)]).is_none());
    assert_eq!(
        get.bind(&[INT]).unwrap().run(key, Some(num(4)), 1),
        Some(Exit::Return(Outcome::Value(num(4))))
    );
    let shadow = compile("my f v = case v: nil -> 0, just x -> x, just n -> n + 1\nf");
    assert!(shadow.bind(&[STR]).is_none());
}

#[test]
fn abort_and_recursive_bottom_do_not_force_a_scalar_result() {
    for (body, expected) in [
        ("builtin::abort \"missing\"", Exit::Abort("missing".into())),
        ("spin 0", Exit::Return(Outcome::Timeout)),
    ] {
        let wrap = compile(&format!(
            "my wrap v = case v: nil -> {body}, just x -> ok x\nmy spin x = spin x\nwrap"
        ));
        let xs = [INT.join(STR)];
        let f = wrap.bind(&xs).unwrap();
        assert_eq!(f.result_type(), "result (int | str) never");
        assert_eq!(wrap.projections(), 4);
        assert_eq!(f.run(Key { owner: 0, tag: 0 }, None, 5), Some(expected));
        assert_eq!(
            f.run(Key { owner: 0, tag: 1 }, Some(num(7)), 0),
            Some(Exit::Return(Outcome::Timeout))
        );
    }
}

#[test]
fn the_export_must_be_a_consumer_and_cannot_skip_initializers() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "my f x = x\nf",
        "my f v = case v: just x -> x\nf",
        "my f v = case v: just x -> x, nil -> nil\nf",
        "my f v = case v: just x -> x, nil -> 0\nmy a = builtin::abort \"cut\"\nf",
        "my f v = case v: just x -> x, nil -> 0\nmy bad x = true + 1\nf",
    ] {
        assert!(lib.compile_consumer(source.into()).is_err(), "{source}");
    }
}

#[test]
fn a_phantom_parameter_still_belongs_to_the_public_signature() {
    use std::sync::Arc;
    use yu_core::{
        effect::nominal::Decl,
        recursive::branch::{
            Expr, Function, Program,
            cases::{Layout, Plan},
        },
    };
    let decl = Decl {
        owner: 17,
        arity: 1,
        layout: vec![None],
    };
    let key = Key { owner: 17, tag: 0 };
    let plan = Plan::resolve(&decl, [(key, 0)]).unwrap();
    let layout = Layout {
        owner: 17,
        name: "void".into(),
        parameters: vec!["a".into()],
        variants: vec![("nothing".into(), 0)],
    };
    let compile = || {
        Program::compile(vec![Function {
            bindings: vec![],
            body: Expr::Literal(num(1)),
        }])
        .unwrap()
    };
    let bad = Layout {
        parameters: vec![],
        ..layout.clone()
    };
    assert!(compile().into_consumer(Arc::new(bad), &plan).is_err());
    let c = compile().into_consumer(Arc::new(layout), &plan).unwrap();
    assert!(c.bind(&[]).is_none());
    assert_eq!(c.bind(&[STR]).unwrap().scalar(), Some(INT));
}

#[test]
fn unhandled_effect_in_an_exported_arm_is_reported_at_its_definition() {
    let src = "act ask:
    our choose: bool -> int
my fire b = ask::choose b
my get v = case v: nil -> 0, just b -> fire b
get";
    let err = Prelude::standard()
        .unwrap()
        .compile_consumer(src.into())
        .unwrap_err();
    assert!(matches!(err.cause, Cause::Unhandled(_)), "{err:?}");
    assert!(src[err.range].contains("fire b"));
}

#[test]
fn a_consumer_can_run_a_handled_action_without_a_synthetic_entry() {
    let get = compile(
        "act ask:
    our run(x: [ask] _) = catch x:
        ask::choose true, k -> k(7)
        v -> v
    our finish(x: [_] _) = catch x:
        choose b, _ -> 8
    our choose: bool -> int
my fire b = ask::choose b
my get v = case v: nil -> 0, just n -> n + ((fire false).run.finish)
get",
    );
    assert!(get.bind(&[STR]).is_none());
    let f = get.bind(&[INT]).unwrap();
    assert_eq!(
        f.run(Key { owner: 0, tag: 1 }, Some(num(4)), 10),
        Some(Exit::Return(Outcome::Value(num(12))))
    );
}
