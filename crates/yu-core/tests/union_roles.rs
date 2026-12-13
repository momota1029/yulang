#![cfg(feature = "syntax")]
use yu_core::{
    effect::{
        Mark,
        nominal::syntax::{Cause, Prelude},
    },
    fatal::Exit,
    interval::Base,
    recursive::branch::{Image, Outcome, Program, Union, Value},
};

const ROLE: &str = "role Decode 'a:
    type value
    our a.decode: value
";
const TO_BIT: &str = "impl Decode int:
    type value = bool
    our n.decode = n == 0
";
const TO_NUM: &str = "impl Decode(bool, value = int):
    our b.decode = if b: 23 else: 91
";
const ASK: &str = "act ask:
    our choose: bool -> int
    our decode(x: [ask] _) = catch x:
        choose b, _ -> 42
    our run(x: [ask] _) = catch x:
        choose b, k -> k(0)
    our finish(x: [ask] _) = catch x:
        choose b, _ -> false
";
const CALL: &str = "(ask::choose true).decode.run.finish";

fn compile(src: &str) -> Program {
    Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap()
}

fn reject(src: &str, cause: Cause) {
    let e = Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap_err();
    assert_eq!(e.cause, cause, "{src}");
    assert!(!src[e.range].trim().is_empty());
}

fn check(src: &str, ty: Base, v: Value) {
    let p = compile(src);
    assert_eq!(
        p.image().entry(0, Base::Bool).unwrap().returns,
        Union::atom(ty)
    );
    let bytes = serde_json::to_vec(p.image()).unwrap();
    let image = serde_json::from_slice::<Image>(&bytes)
        .unwrap()
        .link()
        .unwrap();
    let result = Some(Exit::Return(Outcome::Value(v)));
    assert_eq!(p.run(0, Value::Bit(false), 16), result);
    assert_eq!(image.run(0, Value::Bit(false), 16), result);
}

#[test]
fn role_precedes_the_act_and_runs_only_on_resume() {
    for decl in [
        format!("{ROLE}{TO_BIT}{ASK}"),
        format!("{ASK}{TO_BIT}{ROLE}"),
    ] {
        check(&format!("{decl}{CALL}"), Base::Bool, Value::Bit(true));
        check(
            &format!(
                "{decl}my fire n = if n == 0: ask::choose true else: fire (n - 1)
(fire 3).decode.run.finish"
            ),
            Base::Bool,
            Value::Bit(true),
        );
        check(
            &format!("{decl}ask::decode(ask::choose true)"),
            Base::Int,
            Value::Num(42.into()),
        );
        check(
            &format!("{decl}(ask::choose true).decode.finish"),
            Base::Bool,
            Value::Bit(false),
        );
        reject(
            &format!("{decl}(ask::choose true).decode"),
            Cause::Unhandled(Mark {
                parent: 0,
                op: 0,
                weight: vec![],
            }),
        );
    }
}

#[test]
fn the_output_becomes_the_next_input_and_can_be_overridden() {
    let default = ROLE.replace("type value", "type value = bool");
    let from_int = TO_BIT.replace("    type value = bool\n", "");
    let decl = format!("{TO_NUM}{default}{from_int}");
    check(
        &format!("{decl}(0).decode.decode"),
        Base::Int,
        Value::Num(23.into()),
    );
    check(
        &format!("{decl}(1).decode.decode"),
        Base::Int,
        Value::Num(91.into()),
    );
    check(
        &format!("{decl}false.decode.decode"),
        Base::Bool,
        Value::Bit(false),
    );
    check(
        &format!("{decl}{ASK}(ask::choose true).decode.run.finish.decode"),
        Base::Int,
        Value::Num(23.into()),
    );
}

#[test]
fn every_method_of_one_impl_shares_the_same_named_result() {
    let role = format!("{ROLE}    our a.other: value\n");
    let decl = format!("{TO_BIT}    our n.other = not (n == 0)\n");
    check(
        &format!("{role}{decl}(0).other"),
        Base::Bool,
        Value::Bit(false),
    );
    reject(&format!("{role}{TO_BIT}1"), Cause::InconsistentTypes);
    reject(
        &format!("{role}{TO_BIT}    our n.other = n\n1"),
        Cause::InconsistentTypes,
    );
    reject(
        &format!(
            "{ROLE}{ASK}{}1",
            TO_BIT.replace("n == 0", "(ask::choose true) == 0")
        ),
        Cause::InconsistentTypes,
    );
    reject(
        &format!(
            "{ROLE}{}1",
            TO_BIT.replace("Decode int", "Decode(int, value = bool)")
        ),
        Cause::Duplicate("value".into()),
    );
}

#[test]
fn neither_output_constraints_nor_an_act_can_rescue_a_failed_role() {
    reject(
        &format!("{ASK}{ROLE}{CALL}"),
        Cause::Unknown("decode".into()),
    );
    let also = ROLE.replace("Decode", "Again");
    reject(
        &format!("{ROLE}{ASK}{TO_BIT}{also}{CALL}"),
        Cause::Ambiguous("decode".into()),
    );

    let identity = "impl Decode(int, value = int):\n    our x.decode = x\n";
    for impls in [format!("{identity}{TO_BIT}"), format!("{TO_BIT}{identity}")] {
        // Both are visible but only one result could satisfy the condition.
        reject(
            &format!("{ROLE}{impls}if (0).decode: 1 else: 2"),
            Cause::Ambiguous("decode".into()),
        );
        check(
            &format!("{ROLE}{impls}42"),
            Base::Int,
            Value::Num(42.into()),
        );
    }
}

#[test]
fn inherited_requirements_are_checked_in_the_direction_of_where() {
    let ring = "role Ring 'x:
    where 'x: Add
    type out
    our x.convert: out
impl Ring int:
    type out = bool
    our n.convert = true
";
    let add = "role Add 'a:
    type out
    our a.identity: out
";
    let imp = "impl Add int:
    type out = int
    our n.identity = n
";
    reject(
        &format!("{ring}{add}(1).convert"),
        Cause::Unknown("Add".into()),
    );
    reject(
        &format!("{ring}{add}{imp}{imp}(1).convert"),
        Cause::Ambiguous("Add".into()),
    );
    check(
        &format!("{ring}{add}{imp}(1).convert"),
        Base::Bool,
        Value::Bit(true),
    );
    let other = ring.replace("impl Ring int", "impl Ring bool");
    check(
        &format!("{other}{add}{imp}(1).identity"),
        Base::Int,
        Value::Num(1.into()),
    );
}

#[test]
fn a_cycle_needs_concrete_implementations_for_the_current_input_only() {
    let decl = "role Decode 'a:
    where 'a: Base
    type value
    our a.decode: value
role Base 'a:
    where 'a: Decode
    type value
    our a.identity: value
impl Base int:
    type value = int
    our n.identity = n
";
    let both = format!("{decl}{TO_BIT}{TO_NUM}");
    check(&format!("{both}(0).decode"), Base::Bool, Value::Bit(true));
    reject(
        &format!("{both}(0).decode.decode"),
        Cause::Unknown("Base".into()),
    );
}

#[test]
fn homogeneous_chain_emits_every_call_in_order() {
    let p = compile("my f x = x + 1 + 1 + 1\nf 4");
    let json = serde_json::to_value(p.image()).unwrap();
    let body = json["bodies"][1]["code"].as_array().unwrap();
    assert_eq!(body.iter().filter(|i| i["Op"] == "Add").count(), 3);
    assert_eq!(
        p.run(0, Value::Bit(false), 12),
        Some(Exit::Return(Outcome::Value(Value::Num(7.into()))))
    );
    check(
        "my f x = x - 2 - 1 - 3\nf 10",
        Base::Int,
        Value::Num(4.into()),
    );
    check(
        "my f x = (x + 1 + 1) == 0\nf (-2)",
        Base::Bool,
        Value::Bit(true),
    );
}
