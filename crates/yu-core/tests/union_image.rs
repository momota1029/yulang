//! Use the same public IR and wire format without the syntax feature.
use serde_json::{Value as Json, json};
use yu_core::{
    fatal::Exit,
    interval::Base,
    recursive::branch::{Expr, Function, Image, Outcome, Program, Union, Value, cases::Layout},
};

fn body(body: Expr) -> Function {
    Function {
        bindings: vec![],
        body,
    }
}
fn call(i: usize, arg: Expr) -> Expr {
    Expr::Call(i, Box::new(arg))
}
fn bit(b: bool) -> Expr {
    Expr::Literal(Value::Bit(b))
}
fn choose(test: Expr, yes: Expr, no: Expr) -> Expr {
    Expr::Branch(Box::new(test), Box::new(yes), Box::new(no))
}
fn text(s: &str) -> Expr {
    Expr::Literal(Value::Text(s.into()))
}
fn abort(s: &str) -> Expr {
    Expr::Abort(Box::new(text(s)))
}

fn roundtrip(p: &Program) -> Image {
    serde_json::from_slice(&serde_json::to_vec(p.image()).unwrap()).unwrap()
}

// Same source as Returns.Heads.Tests.wide. The number of input keys
// and the shared instruction body are independent of the result arity.
#[test]
fn extra_result_columns_do_not_multiply_specializations() {
    let mut previous = None;
    for arity in [1, 19] {
        let layout = Layout {
            owner: 0,
            name: "wide".into(),
            parameters: (0..arity).map(|i| format!("p{i}")).collect(),
            variants: vec![("first".into(), 1)],
        };
        let make = Expr::Make(layout.into(), 0, Some(Box::new(Expr::Read(0))));
        let program = Program::compile(vec![body(make)]).unwrap();
        let image = roundtrip(&program);
        let wire = serde_json::to_value(&image).unwrap();
        let bodies = wire["bodies"].as_array().unwrap();
        assert_eq!(bodies.len(), 1);
        if let Some(code) = previous.replace(bodies[0]["code"].clone()) {
            assert_eq!(bodies[0]["code"], code);
        }
        assert_eq!(image.entries().count(), 5);
        for a in [Base::Int, Base::Bool, Base::Str, Base::Rat, Base::Float] {
            let entry = image.entry(0, a).unwrap();
            let result = entry.nominal.as_ref().unwrap();
            let mut columns = vec![Union::NEVER; arity + 1];
            columns[1] = Union::atom(a);
            assert_eq!(result.columns, columns);
        }
        image.link().unwrap();
    }
}

fn sample() -> Program {
    Program::compile(vec![
        body(call(1, choose(Expr::Read(0), bit(false), text("no")))),
        body(call(2, Expr::Read(0))),
        body(Expr::Read(0)),
        body(Expr::Abort(Box::new(Expr::Read(0)))),
    ])
    .unwrap()
}

#[test]
fn one_body_has_different_static_calls_for_each_input_and_a_switch_only_at_the_join() {
    let p = sample();
    let image = roundtrip(&p);
    assert_eq!(image.entries().count(), 12);
    assert_eq!(image.entry(0, Base::Bool).unwrap().calls, [11]);
    assert!(image.entry(0, Base::Str).is_none());
    for (k, pc) in [
        (Base::Int, 12),
        (Base::Bool, 13),
        (Base::Str, 14),
        (Base::Rat, 15),
        (Base::Float, 16),
    ] {
        let e = image.entry(1, k).unwrap();
        assert_eq!(e.returns, Union::atom(k));
        assert_eq!(e.calls, [pc]);
    }
    assert_eq!(image.entry(3, Base::Str).unwrap().returns, Union::NEVER);
    assert!(image.entry(3, Base::Int).is_none());
    let binary = image.link().unwrap();
    for (b, v) in [(true, Value::Bit(false)), (false, Value::Text("no".into()))] {
        assert_eq!(
            binary.run(0, Value::Bit(b), 3),
            Some(Exit::Return(Outcome::Value(v)))
        );
        assert_eq!(
            binary.run(0, Value::Bit(b), 2),
            Some(Exit::Return(Outcome::Timeout))
        );
    }
    assert_eq!(
        binary.run(3, Value::Text("stop".into()), 1),
        Some(Exit::Abort("stop".into()))
    );
    assert_eq!(binary.run(0, Value::Text("bad".into()), 5), None);
    let huge = Value::Num((num_bigint::BigInt::from(1) << 150usize) + 4);
    assert_eq!(
        binary.run(1, huge.clone(), 2),
        Some(Exit::Return(Outcome::Value(huge)))
    );
}

#[test]
fn compacting_dead_calls_preserves_nested_joins_and_operands_after_the_join() {
    let p = Program::compile(vec![
        body(call(
            1,
            choose(
                Expr::Read(0),
                choose(bit(false), call(1, abort("unused")), call(1, text("live"))),
                choose(bit(true), call(1, abort("taken")), call(1, text("unused"))),
            ),
        )),
        body(Expr::Read(0)),
    ])
    .unwrap();
    assert_eq!(p.image().entry(0, Base::Bool).unwrap().calls, [8, 8, 8]);
    let binary = p.into_image().link().unwrap();
    assert_eq!(
        binary.run(0, Value::Bit(true), 2),
        Some(Exit::Return(Outcome::Value(Value::Text("live".into()))))
    );
    assert_eq!(
        binary.run(0, Value::Bit(false), 2),
        Some(Exit::Abort("taken".into()))
    );
}

#[test]
fn dead_condition_does_not_reopen_its_nested_branches() {
    let p = Program::compile(vec![
        body(choose(
            Expr::Read(0),
            choose(abort("test"), call(1, bit(false)), call(1, bit(true))),
            call(1, bit(false)),
        )),
        body(Expr::Read(0)),
    ])
    .unwrap();
    assert_eq!(p.image().entry(0, Base::Bool).unwrap().calls, [7]);
    let binary = p.into_image().link().unwrap();
    assert_eq!(
        binary.run(0, Value::Bit(true), 2),
        Some(Exit::Abort("test".into()))
    );
    assert_eq!(
        binary.run(0, Value::Bit(false), 2),
        Some(Exit::Return(Outcome::Value(Value::Bit(false))))
    );
}

#[test]
fn recursive_bottom_is_callable_and_has_no_unrolling_in_the_image() {
    let p = Program::compile(vec![body(call(0, Expr::Read(0)))]).unwrap();
    for (pc, e) in p.image().entries() {
        assert_eq!(e.calls, [pc]);
        assert_eq!(e.returns, Union::NEVER);
    }
    let exec = roundtrip(&p).link().unwrap();
    assert_eq!(
        exec.run(0, Value::Text("x".into()), 10000),
        Some(Exit::Return(Outcome::Timeout))
    );
}

fn reject(edit: impl FnOnce(&mut Json)) {
    let mut file = serde_json::to_value(sample().image()).unwrap();
    edit(&mut file["bodies"]);
    let image: Image = serde_json::from_value(file).unwrap();
    assert!(image.link().is_err());
}

#[test]
fn reloading_checks_all_arms_targets_slots_and_return_masks() {
    reject(|b| b[0]["entries"][1]["calls"] = json!([7]));
    reject(|b| b[0]["entries"][1]["calls"] = json!([11, 11]));
    reject(|b| b[0]["entries"][1]["calls"] = json!([]));
    reject(|b| b[1]["entries"][2] = Json::Null);
    reject(|b| b[1]["entries"][2]["calls"] = json!([999999]));
    reject(|b| b[2]["entries"][2]["returns"] = json!(0));
    reject(|b| b[3]["entries"][2]["returns"] = json!(128));
    reject(|b| b[0]["code"][0] = json!({"Load":55}));
    reject(|b| b[0]["code"][1] = json!({"JumpUnless":0}));
    reject(|b| b[0]["code"][3] = json!({"Jump":100}));
    reject(|b| b[0]["code"][4] = json!({"Push":{"Num":"1"}}));
    reject(|b| b[1]["code"][1] = json!({"Invoke":2}));
    reject(|b| b[0]["code"][0] = json!("Return"));
}

#[test]
fn index_operands_are_checked_on_every_reload() {
    use yu_core::recursive::branch::ListSpan;
    let select = |span| Expr::Index(span, Box::new(Expr::Literal(Value::Num(0.into()))));
    let span = ListSpan { start: 1, count: 2 };
    let p = Program::compile(vec![Function {
        bindings: vec![bit(true), text("other")],
        body: select(span),
    }])
    .unwrap();
    let expected = Union::atom(Base::Bool).join(Union::atom(Base::Str));
    let original = serde_json::to_value(p.image()).unwrap();
    for (_, entry) in p.image().entries() {
        assert_eq!(entry.returns, expected)
    }
    let linked = roundtrip(&p).link().unwrap();
    assert_eq!(
        linked.run(0, Value::Num(5.into()), 1),
        Some(Exit::Return(Outcome::Value(Value::Bit(true))))
    );
    for bad in [
        json!({"start":1,"count":3}),
        json!({"start":usize::MAX,"count":1}),
        json!({"start":1,"count":usize::MAX}),
        json!({"start":0,"count":2}),
    ] {
        let mut file = original.clone();
        file["bodies"][0]["code"][3]["Index"] = bad;
        assert!(
            serde_json::from_value::<Image>(file)
                .unwrap()
                .link()
                .is_err()
        );
    }
    let mut file = original;
    file["bodies"][0]["code"][2] = json!({"Push":{"Bit":true}});
    assert!(
        serde_json::from_value::<Image>(file)
            .unwrap()
            .link()
            .is_err()
    );
    assert!(Program::compile(vec![body(select(span))]).is_err());
}

#[test]
fn annotation_publishes_the_bound_and_specializes_with_the_actual_argument() {
    let ty = Union::atom(Base::Int).join(Union::atom(Base::Bool));
    let p = Program::compile(vec![
        body(call(1, Expr::Ascribe(ty, Box::new(Expr::Read(0))))),
        body(Expr::Read(0)),
    ])
    .unwrap();
    let image = roundtrip(&p);
    assert_eq!(p.signature(0).unwrap().upper, ty);
    assert!(image.entry(0, Base::Str).is_none());
    for (k, pc) in [(Base::Int, 6), (Base::Bool, 7)] {
        let entry = image.entry(0, k).unwrap();
        assert_eq!(entry.returns, ty);
        assert_eq!(entry.calls, [pc]);
    }
    let binary = image.link().unwrap();
    for v in [Value::Bit(false), Value::Num(42.into())] {
        assert_eq!(
            binary.run(0, v.clone(), 2),
            Some(Exit::Return(Outcome::Value(v)))
        );
    }
    assert_eq!(binary.run(0, Value::Text("s".into()), 2), None);
}

#[test]
fn private_initializers_must_be_ordered_even_through_an_indirect_call() {
    let int = Union::atom(Base::Int);
    let body = |code: Json, calls: Vec<usize>| {
        json!({
            "code": code, "entries": [null, {"returns": int, "calls": calls}, null, null, null],
        })
    };
    let source = json!({
        "initializers": 2,
        "bodies": [
            body(json!([{"Capture":1},"Return"]), vec![]),
            body(json!([{"Capture":0},"Return"]), vec![]),
            body(json!([{"Push":{"Num":"7"}},"Return"]), vec![]),
            body(json!([{"Push":{"Bit":false}},{"Invoke":0},"Return"]), vec![7]),
        ],
    });
    let link = |wire| serde_json::from_value::<Image>(wire).unwrap().link();
    let image = link(source.clone()).unwrap();
    assert_eq!(
        image.run(0, Value::Bit(false), 2),
        Some(Exit::Return(Outcome::Value(Value::Num(7.into()))))
    );
    assert!(image.run(3, Value::Bit(false), 2).is_none());
    let invalid = |edit: fn(&mut Json)| {
        let mut wire = source.clone();
        edit(&mut wire);
        assert!(link(wire).is_err());
    };
    invalid(|w| w["initializers"] = json!(usize::MAX));
    invalid(|w| w["initializers"] = json!(0));
    invalid(|w| w["bodies"][1]["code"][0] = json!({"Capture":1}));
    invalid(|w| w["bodies"][2]["code"][0] = json!({"Capture":0}));
    invalid(|w| w["bodies"][3]["entries"][1]["calls"] = json!([13]));
    invalid(|w| w["bodies"][3]["entries"][1] = Json::Null);
    invalid(|w| w["bodies"][2]["entries"][0] = w["bodies"][2]["entries"][1].clone());
    invalid(|w| {
        w["bodies"][1]["code"] =
            json!([{"Push":{"Num":"0"}},{"CapturedIndex":{"start":0,"count":2}},"Return"])
    });
    invalid(|w| {
        w["bodies"][0]["code"] =
            json!([{"Push":{"Num":"0"}},{"CapturedIndex":{"start":usize::MAX,"count":1}},"Return"])
    });
}

#[test]
fn nominal_results_and_computed_dispatch_keep_the_full_owner_after_linking() {
    use std::sync::Arc;
    use yu_core::{
        effect::nominal::{Decl, Key},
        recursive::branch::cases::{Input, Plan},
    };

    for owner in [0, u32::MAX as usize, usize::MAX] {
        let layout = Arc::new(Layout {
            owner,
            name: "choice".into(),
            parameters: vec!["a".into()],
            variants: vec![("empty".into(), 0), ("full".into(), 1)],
        });
        let decl = Decl {
            owner,
            arity: 1,
            layout: vec![None, Some(0)],
        };
        let key = |tag| Key { owner, tag };
        let plan = Plan::resolve(&decl, [(key(0), 2), (key(1), 3)]).unwrap();
        let make = choose(
            Expr::Read(0),
            Expr::Make(layout.clone(), 1, Some(text("kept").into())),
            Expr::Make(layout.clone(), 0, None),
        );
        let input = Input::Value(layout, call(0, Expr::Read(0)));
        let program = Program::compile(vec![
            body(make),
            body(Expr::Case(plan.into(), Box::new(input))),
            body(text("none")),
            body(Expr::Read(0)),
        ])
        .unwrap();
        let linked = roundtrip(&program).link().unwrap();
        for (b, name, expected) in [(false, "empty", "none"), (true, "full", "kept")] {
            let tagged = Outcome::Tagged {
                key: key(usize::from(b)),
                name: format!("choice::{name}"),
                payload: b.then(|| Value::Text("kept".into())),
            };
            let selected = Outcome::Value(Value::Text(expected.into()));
            for (entry, outcome) in [(0, tagged), (1, selected)] {
                let result = Some(Exit::Return(outcome));
                assert_eq!(program.run(entry, Value::Bit(b), 8), result);
                assert_eq!(linked.run(entry, Value::Bit(b), 8), result);
            }
        }
    }
}
