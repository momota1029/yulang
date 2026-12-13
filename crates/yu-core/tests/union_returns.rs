#![cfg(feature = "syntax")]

use serde_json::{Value as Json, json};
use yu_core::{
    effect::nominal::{
        Key,
        syntax::{Cause, Prelude},
    },
    fatal::Exit,
    interval::Base,
    recursive::branch::{Error, Image, Outcome, Program, Union, Value},
};

fn compile(s: &str) -> Program {
    Prelude::standard()
        .unwrap()
        .compile_program(s.into())
        .unwrap()
}

fn wire(p: &Program) -> Json {
    serde_json::to_value(p.image()).unwrap()
}

fn sample(p: &Program, ty: &str, want: Exit<Outcome>) {
    assert_eq!(p.image().result_type(0, Base::Bool).unwrap(), ty);
    let image: Image = serde_json::from_value(wire(p)).unwrap();
    let vm = image.link().unwrap();
    for depth in [0, 1, 2, 3, 8, 4096] {
        let source = p.run(0, Value::Bit(false), depth);
        assert_eq!(vm.run(0, Value::Bit(false), depth), source);
        if depth == 4096 {
            assert_eq!(source.as_ref(), Some(&want));
        }
    }
}

fn num(i: i32) -> Value {
    Value::Num(i.into())
}

fn tagged(owner: usize, tag: usize, name: &str, payload: Option<Value>) -> Exit<Outcome> {
    Exit::Return(Outcome::Tagged {
        key: Key { owner, tag },
        name: name.to_owned(),
        payload,
    })
}

const RECURSIVE: &str = "my pick x = if x == 0: nil else: if x == 1: just x else: pick (x - 1)
my get v = case v: nil -> 0, just n -> n
my a = pick 4
(get a) + (get a)";

#[test]
fn one_evaluation_two_dispatches_in_a_strict_binding() {
    let p = compile(RECURSIVE);
    sample(&p, "int", Exit::Return(Outcome::Value(num(2))));
    let json = wire(&p);
    let code = json["bodies"][0]["code"].as_array().unwrap();
    assert_eq!(code.iter().filter(|x| x.get("Invoke").is_some()).count(), 1);
    assert_eq!(
        code.iter().filter(|x| x.get("Dispatch").is_some()).count(),
        2
    );
    assert_eq!(
        p.run(0, Value::Bit(false), 4),
        Some(Exit::Return(Outcome::Timeout))
    );
    assert!(p.image().entry(1, Base::Str).is_none());
    let p = compile(&RECURSIVE.replace("pick 4", "pick 0"));
    sample(&p, "int", Exit::Return(Outcome::Value(num(0))));
}

#[test]
fn payload_projections_share_one_input_and_keep_distinct_parameters() {
    let p = compile("my wrap x = if true: ok x else: err \"bad\"\nwrap 4");
    assert_eq!(
        p.image().result_type(1, Base::Bool).unwrap(),
        "result bool str"
    );
    assert!(p.signature(1).is_none());
    let cols = p.projections(1).unwrap();
    assert_eq!(cols.len(), 3);
    assert!(cols[1].forwards && !cols[2].forwards);
    assert_eq!(cols[2].lower, Union::atom(Base::Str));
    sample(
        &p,
        "result int str",
        tagged(1, 0, "result::ok", Some(num(4))),
    );
    let p = compile("my wrap x = if x: opt::just 2 else: opt::nil\nwrap false");
    sample(&p, "opt int", tagged(0, 0, "opt::nil", None));
    sample(&compile("nil"), "opt never", tagged(0, 0, "opt::nil", None));
}

#[test]
fn generalize_an_enum_producer_and_a_consumer_returning_an_enum() {
    let p = compile(
        "my a = wrap true
my wrap n = just n
my inc v = case v: nil -> nil, just n -> just (n + 1)
my yes z = case z: nil -> false, just b -> b
if yes a: inc (wrap 9) else: nil",
    );
    sample(&p, "opt int", tagged(0, 1, "opt::just", Some(num(10))));
}

#[test]
fn forward_and_mutually_recursive_producers_constrain_unused_arms() {
    let p = compile(
        "my f x = g x
my g x = if x == 0: just x else: f (x - 1)
case f 1000: nil -> false, just x -> x",
    );
    sample(&p, "int | bool", Exit::Return(Outcome::Value(num(0))));
    for i in [1, 2] {
        assert_eq!(p.image().result_type(i, Base::Int).unwrap(), "opt int");
        assert!(p.image().entry(i, Base::Str).is_none());
    }
}

#[test]
fn custom_enum_parameter_order_and_later_cases_are_independent() {
    let p = compile(
        "enum r 'a 'b = left 'b | right 'a
my pick b = if b: r::left \"kept\" else: r::right 3
my x = pick true
case x: r::left y -> y, r::right n -> n + 1",
    );
    assert_eq!(p.image().result_type(1, Base::Bool).unwrap(), "r int str");
    sample(
        &p,
        "int | str",
        Exit::Return(Outcome::Value(Value::Text("kept".into()))),
    );
}

#[test]
fn never_and_compacted_dispatch_ranges_preserve_the_first_abort() {
    let src = "my make x = if x: just \"kept\" else: builtin::abort \"stop\"
my get v = case v: nil -> \"empty\", just x -> x
if false: get (make (builtin::abort \"cut\")) else: get (make true)";
    let p = compile(src);
    sample(
        &p,
        "str",
        Exit::Return(Outcome::Value(Value::Text("kept".into()))),
    );
    let p = compile(&src.replace("make true", "make false"));
    sample(&p, "str", Exit::Abort("stop".into()));
    let p = compile(
        "my x = just (builtin::abort \"first\")\ncase x: just y -> builtin::abort \"second\", nil -> 0",
    );
    sample(&p, "int", Exit::Abort("first".into()));
}

#[test]
fn invalid_uses_and_mismatched_owners_are_rejected_before_execution() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "my f x = just x\n(f 2) + 1",
        "my f x = if x: just 0 else: ok 0\nf true",
        "my f x = just x\ncase f 1: ok x -> x, err _ -> 0",
        "my f x = just x\ncase f \"s\": nil -> 0, just x -> x + 1",
        "my f x = just x\ncase f \"s\": nil -> 0, just x -> x, just y -> y + 1",
        "enum r 'a = l 'a | r 'a\nmy f x = r::l x\ncase f \"s\": r::l y -> y, r::r z -> z + 1",
        "my a = just 1\nif a: 2 else: 3",
    ] {
        let err = lib.compile_program(src.into()).unwrap_err();
        assert_eq!(err.cause, Cause::Branch(Error::Inconsistent), "{src}");
    }
}

#[test]
fn reloading_checks_layout_masks_tags_and_dispatch_width_before_running() {
    let p = compile(RECURSIVE);
    for (path, bad) in [
        ("/layouts/0/variants/1/1", json!(2)),
        ("/layouts/0/owner", json!(9)),
        ("/bodies/1/code/5/Make/tag", json!(9)),
        ("/bodies/1/entries/0/nominal/columns", json!([])),
        ("/bodies/1/entries/0/nominal/columns/0", json!(1)),
        ("/bodies/1/entries/0/nominal/columns/1", json!(4)),
        ("/bodies/0/code/3/Dispatch/count", json!(1)),
        ("/bodies/0/code/3/Dispatch/start", json!(usize::MAX)),
        ("/bodies/0/code/3/Dispatch/owner", json!(1)),
    ] {
        let mut v = wire(&p);
        *v.pointer_mut(path).unwrap() = bad;
        assert!(
            serde_json::from_value::<Image>(v).unwrap().link().is_err(),
            "{path}"
        );
    }
}
