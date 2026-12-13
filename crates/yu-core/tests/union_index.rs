#![cfg(feature = "syntax")]
use yu_core::{
    effect::nominal::syntax::Prelude,
    fatal::Exit,
    interval::Base,
    recursive::branch::{Image, Outcome, Program, Value},
};

fn compile(src: &str) -> Program {
    Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
}

fn check(src: &str, ty: &str, out: Exit<Outcome>) {
    let p = compile(src);
    assert_eq!(
        p.image().result_type(0, Base::Bool).as_deref(),
        Some(ty),
        "{src}"
    );
    let wire = serde_json::to_vec(p.image()).unwrap();
    let loaded = serde_json::from_slice::<Image>(&wire)
        .unwrap()
        .link()
        .unwrap();
    assert_eq!(
        p.run(0, Value::Bit(false), 80).as_ref(),
        Some(&out),
        "{src}"
    );
    assert_eq!(loaded.run(0, Value::Bit(false), 80), Some(out), "{src}");
}

fn num(n: i32) -> Exit<Outcome> {
    Exit::Return(Outcome::Value(Value::Num(n.into())))
}
fn text(s: &str) -> Exit<Outcome> {
    Exit::Return(Outcome::Value(Value::Text(s.into())))
}

#[test]
fn whole_element_union_survives_alias_call_and_reload() {
    check("my xs = [2, 3]\nmy ys = xs\nxs[0] + ys[1]", "int", num(5));
    check("my xs = [2, 3]\n5 - xs[0]", "int", num(3));
    check(
        "my id x = x\nmy xs = [7, \"s\"]\nmy ys = xs\nid ys[1]",
        "int | str",
        text("s"),
    );
    check(
        "my id x = x\nmy xs = [7, \"s\"]\nmy ys = xs\nid (ys[0])",
        "int | str",
        num(7),
    );
    check(
        "my xs = [1, 2]\nmy ys = xs\nmy xs = [true]\nif xs[0]: ys[1] else: ys[0]",
        "int",
        num(2),
    );
}

#[test]
fn indexed_functions_specialize_and_compute_the_index_at_run_time() {
    check(
        "my pick i = [5, \"abc\"][i]\npick 1",
        "int | str",
        text("abc"),
    );
    check(
        "my f x = [1, x, x]\nmy a = f true\nmy b = f 4\nmy k = 2\nb[k]",
        "int",
        num(4),
    );
    check(
        "my f x = [1, x]\nmy pick i = f(i)[i]\npick 1",
        "int",
        num(1),
    );
    check(
        "my down n = if n == 0: 1 else: down (n - 1)\nmy a = [8, down 3]\na[down 2]",
        "int",
        num(1),
    );
}

#[test]
fn all_elements_run_before_an_index_and_a_builder_argument_runs_only_once() {
    check(
        "[1, builtin::abort \"later\"][0]",
        "int",
        Exit::Abort("later".into()),
    );
    check(
        "[builtin::abort \"first\", builtin::abort \"later\"][builtin::abort \"key\"]",
        "never",
        Exit::Abort("first".into()),
    );
    check(
        "my e x = []\nmy a = e (builtin::abort \"arg\")\na[1]",
        "never",
        Exit::Abort("arg".into()),
    );
    check(
        "my xs = [1]\nxs[builtin::abort \"key\"]",
        "int",
        Exit::Abort("key".into()),
    );
    let src = "my id x = x\nmy f x = [x, x, x]\nmy a = f (id 6)\na[2]";
    let p = compile(src);
    assert_eq!(p.image().entry(0, Base::Bool).unwrap().calls.len(), 1);
    assert_eq!(p.run(0, Value::Bit(true), 3), Some(num(6)));
}

#[test]
fn bounds_are_fatal_but_a_dead_arm_does_not_read() {
    for i in ["-1", "2", "999999999999999999999999999999999"] {
        check(
            &format!("[1, 2][{i}]"),
            "int",
            Exit::Abort(format!("index {i} out of bounds for length 2").into()),
        );
    }
    check(
        "[][0]",
        "never",
        Exit::Abort("index 0 out of bounds for length 0".into()),
    );
    check("my xs = [1, 2]\nif true: xs[0] else: xs[-1]", "int", num(1));
    check(
        "my xs = [1, 2]\nif false: xs[0] else: xs[-1]",
        "int",
        Exit::Abort("index -1 out of bounds for length 2".into()),
    );
    check("my e = []\nif true: \"ok\" else: e[0]", "str", text("ok"));
}

#[test]
fn reject_noninteger_indices_and_invalid_uses_of_union_members() {
    let prelude = Prelude::standard().unwrap();
    for src in [
        "[1][false]",
        "[1][\"a\"]",
        "my a = [true,1]\nif a[0]: 1 else: 2",
        "my inc x = x + 1\nmy a = [1,true]\ninc a[0]",
        "my a = [1]\na [0]",
        "my a = [1]\na[0,1]",
        "my a = [1]\na[]",
        "my xs = ys\nmy ys = [1]\nxs[0]",
    ] {
        assert!(prelude.compile_program(src.into()).is_err(), "{src}");
    }
}
