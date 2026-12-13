use serde_json::json;
use yu_core::{
    effect::{Arm, Instr, Mark, Pattern, Value as Data, infer},
    fatal::Exit,
    interval::Base,
    method::{Direct, Scope, Selection, Target},
    recursive::branch::{
        Executable, Expr, Function, Image, Outcome, Program, Union, Value,
        action::{Action, Closed, Error},
    },
};

fn mark(parent: u64, op: u64, w: i64) -> Mark {
    Mark {
        parent,
        op,
        weight: vec![w],
    }
}

fn request(b: bool) -> Action {
    Action::new(Instr::Send(mark(0, 0, 0), b), &|_, _| false).unwrap()
}

fn arm(pattern: Pattern, body: Instr) -> Arm {
    Arm {
        target: Some(mark(0, 0, 0)),
        pattern,
        body,
        guard: None,
    }
}

fn finish(a: Action) -> Action {
    a.install(
        vec![arm(Pattern::Bind, Instr::Lit(Data::Int(8)))],
        vec![],
        &|_, p| p == 0,
    )
    .unwrap()
}

fn choose(b: bool) -> Action {
    request(b)
        .install(
            vec![arm(Pattern::Bit(true), Instr::Resume(0, 7))],
            vec![],
            &|_, p| p == 0,
        )
        .unwrap()
}

fn body(e: Expr) -> Function {
    Function {
        bindings: vec![],
        body: e,
    }
}

fn compile(a: Action, fuel: usize) -> Image {
    let x = Expr::Action(Box::new(a.close(fuel).unwrap()));
    Program::compile(vec![body(Expr::Call(1, Box::new(x))), body(Expr::Read(0))])
        .unwrap()
        .into_image()
}

#[test]
fn lookup_observes_both_tiers_distinct_parents_and_the_current_zone() {
    let mut scope = Scope::default();
    for p in [0, 1] {
        scope.effect_methods.insert((p, 4), 5);
    }
    let pair = |o| {
        Action::new(
            Instr::Seq(
                Box::new(Instr::Send(mark(0, 0, 0), true)),
                Box::new(Instr::Send(o, false)),
            ),
            &|_, _| false,
        )
        .unwrap()
    };
    let picked = Selection::Unique(Target::Effect(0, 5));
    assert_eq!(pair(mark(0, 1, 0)).resolve(&scope, 4, |_| []), picked);
    assert_eq!(
        pair(mark(1, 1, 0)).resolve(&scope, 4, |_| []),
        Selection::Ambiguous
    );
    assert_eq!(pair(mark(1, 1, -1)).resolve(&scope, 4, |_| []), picked);
    assert_eq!(
        finish(request(true)).resolve(&scope, 4, |_| []),
        Selection::Missing
    );
    scope.roles.push(8);
    scope.role_methods.insert((8, 4), 6);
    assert_eq!(
        request(true).resolve(&scope, 4, |_| []),
        Selection::Unique(Target::Role(8, 6))
    );
    let direct = Direct::Member(1, 3);
    assert_eq!(
        request(true).resolve(&scope, 4, |_| [direct]),
        Selection::Unique(Target::Direct(direct))
    );
}

#[test]
fn partial_arms_forward_and_shallow_resume_keeps_the_original_row() {
    fn shareable<T: Send + Sync>() {}
    shareable::<Executable>();
    for (b, v) in [(true, 7), (false, 8)] {
        assert_eq!(
            choose(b).close(50).unwrap_err(),
            Error::Unhandled(mark(0, 0, 0))
        );
        let image = compile(finish(choose(b)), 80);
        assert_eq!(image.entry(0, Base::Bool).unwrap().calls, [6]);
        let encoded = serde_json::to_vec(&image).unwrap();
        let program = serde_json::from_slice::<Image>(&encoded)
            .unwrap()
            .link()
            .unwrap();
        assert_eq!(
            program.run(0, Value::Bit(true), 2),
            Some(Exit::Return(Outcome::Value(Value::Num(v.into()))))
        );
    }
    let program = compile(finish(choose(true)), 1).link().unwrap();
    assert_eq!(
        program.run(0, Value::Bit(true), 2),
        Some(Exit::Return(Outcome::Timeout))
    );
    let twice = Action::new(
        Instr::Seq(
            Box::new(Instr::Send(mark(0, 0, 0), true)),
            Box::new(Instr::Send(mark(0, 0, 0), false)),
        ),
        &|_, _| false,
    )
    .unwrap();
    let resumed = twice
        .install(
            vec![arm(Pattern::Bind, Instr::Resume(0, 7))],
            vec![],
            &|_, _| true,
        )
        .unwrap();
    assert_eq!(
        resumed.close(80).unwrap_err(),
        Error::Unhandled(mark(0, 0, 0))
    );
}

#[test]
fn typed_return_union_selects_a_runtime_entry_and_open_or_forged_results_fail() {
    let op = arm(Pattern::Bind, Instr::Lit(Data::Bit(false)));
    assert_eq!(
        request(true)
            .install(vec![op.clone()], vec![], &|_, _| false)
            .unwrap_err(),
        Error::Type(infer::Error::Denied(0))
    );
    let x = request(true)
        .install(vec![op], vec![], &|_, _| true)
        .unwrap();
    let image = compile(x, 80);
    let entry = image.entry(0, Base::Bool).unwrap();
    assert_eq!(entry.calls, [11]);
    assert_eq!(
        entry.returns,
        Union::atom(Base::Int).join(Union::atom(Base::Bool))
    );
    let mut wire = serde_json::to_value(&image).unwrap();
    assert_eq!(
        image.link().unwrap().run(0, Value::Bit(false), 2),
        Some(Exit::Return(Outcome::Value(Value::Bit(false))))
    );
    wire["bodies"][0]["entries"][1]["calls"] = json!([6]);
    assert!(
        serde_json::from_value::<Image>(wire.clone())
            .unwrap()
            .link()
            .is_err()
    );
    wire["bodies"][0]["code"][0]["Action"]["code"] = json!({"Send":[mark(0,0,0),true]});
    assert!(serde_json::from_value::<Image>(wire).is_err());
    let tag = Instr::Tag("bad".into(), Box::new(Instr::Lit(Data::Int(1))));
    assert_eq!(
        Action::new(tag, &|_, _| false)
            .unwrap()
            .close(20)
            .unwrap_err(),
        Error::NonScalar
    );
}

#[test]
fn decoding_keeps_arm_order_guards_and_resume_slots() {
    for (b, expected) in [(true, 7), (false, 8)] {
        let mut guarded = arm(
            Pattern::Bind,
            Instr::Seq(
                Box::new(Instr::Lit(Data::Int(7))),
                Box::new(Instr::ResumeVar(0, 0)),
            ),
        );
        guarded.guard = Some(Instr::Read(0));
        let fallback = arm(Pattern::Bind, Instr::Lit(Data::Int(8)));
        let handled = request(b)
            .install(vec![guarded, fallback], vec![], &|_, _| true)
            .unwrap();
        let image = compile(finish(handled), 128);
        let wire = serde_json::to_vec(&image).unwrap();
        let p = serde_json::from_slice::<Image>(&wire)
            .unwrap()
            .link()
            .unwrap();
        assert_eq!(
            p.run(0, Value::Bit(true), 2),
            Some(Exit::Return(Outcome::Value(Value::Num(expected.into()))))
        );
    }
}

#[test]
fn flat_handlers_reject_incomplete_or_open_terms_and_load_previous_images() {
    let int = json!({"Lit":{"Int":0}});
    let open = json!({"Send":[mark(0,0,0),true]});
    let legacy: Closed = serde_json::from_value(json!({"code":int,"fuel":42})).unwrap();
    assert_eq!(
        serde_json::to_value(legacy).unwrap(),
        json!({"code":[int],"fuel":42})
    );
    for code in [
        json!([]),
        json!([int, int]),
        json!([open]),
        json!([int, "Seq"]),
        json!([int,{"Cases":true}]),
        json!([int,{"Arm":[null,"Bind",true,false]}]),
        json!([int,{"Arm":[null,"Bind",false,true]}]),
        json!([int,{"Install":[true,false]}]),
    ] {
        assert!(
            serde_json::from_value::<Closed>(json!({"code":code,"fuel":42})).is_err(),
            "{code}"
        );
    }
}
