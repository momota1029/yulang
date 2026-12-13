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

#[test]
fn annotations_pin_a_computation_but_each_empty_value_use_is_fresh() {
    let bounds = || Exit::Abort("index 0 out of bounds for length 0".into());
    check(
        "my e = []\nmy copy = e\nmy a: list int = copy\nmy b: list str = copy\nb[0]",
        "str",
        bounds(),
    );
    check(
        "my f x = []\nmy a: list int = f true\nmy b: list str = f true\na[0]",
        "int",
        bounds(),
    );
    check(
        "my f x = []\nmy e = f 0\nmy y = e[0]\nmy a: list bool = e\ny",
        "bool",
        bounds(),
    );
    check(
        "my e: list str = []\nmy f i = e[i]\nif false: f 0 else: 1",
        "int | str",
        num(1),
    );
    check(
        "my a: list never = []\nmy v: int = a[0]\nv",
        "int",
        bounds(),
    );
}

#[test]
fn annotations_reach_earlier_reads_and_survive_shadowing_without_copying_values() {
    check(
        "my xs = [builtin::abort \"first\"]\nmy old = xs\nmy v = xs[0]\nmy xs = [true]\nmy old: list str = old\nmy b: list bool = xs\nv",
        "str",
        Exit::Abort("first".into()),
    );
    check(
        "my id x = x\nmy f x = [1, x, x]\nmy xs = f (id 42)\nmy v = xs[1]\nmy a = xs\nmy b: list int = a\nmy c: list int = b\nv + c[0]",
        "int",
        num(43),
    );
    let plain = compile("my xs = [1, 2]\nxs[1]");
    let typed = compile("my xs: list int = [1, 2]\nmy ys: list int = xs\nys[1]");
    assert_eq!(
        serde_json::to_value(plain.image()).unwrap(),
        serde_json::to_value(typed.image()).unwrap()
    );
}

#[test]
fn incompatible_uses_fail_even_when_no_index_runs() {
    use yu_core::{effect::nominal::syntax::Cause, recursive::branch::Error};
    let lib = Prelude::standard().unwrap();
    for src in [
        "my a: list int = []\nmy b: list str = a\n1",
        "my f x = []\nmy a = f 0\nmy b: list bool = a\nmy c: list str = a\n1",
        "my f x = [x, x]\nmy a = f 2\nmy b: list str = a\n1",
        "my a = [0, true]\nmy b: list int = a\n1",
        "my a = [0]\nmy b: list never = a\n1",
        "my a: list int = []\nmy b: str = a[0]\n1",
        "my f x = []\nmy xs = f 0\nmy b = xs[0] + 1\nmy c: list str = xs\nb",
        "my a: int = builtin::abort \"no\"\nmy b: str = a\n1",
        "my a = [builtin::abort \"x\"]\nmy b: list str = a\nmy c: list int = a\n0",
    ] {
        let e = lib.compile_program(src.into()).unwrap_err();
        assert_eq!(e.cause, Cause::Branch(Error::Inconsistent), "{src}");
    }
}

#[test]
fn annotations_cannot_reinterpret_an_unrelated_nominal_type() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "enum int = custom\nmy a: int = 1\na",
        "enum list 'a = item 'a\nmy xs: list int = [1]\nxs[0]",
        "my a: list int str = [1]\na[0]",
        "my a: list (int | str) = [1]\na[0]",
    ] {
        assert!(lib.compile_program(src.into()).is_err(), "{src}");
    }
}

#[test]
fn scalar_ascriptions_constrain_recursive_entries_and_keep_bottom() {
    check("my f x = x as int\nf 3", "int", num(3));
    check(
        "my f x = if x: ((builtin::abort \"dead\") as never) else: (if x: f x else: 1)\nf false",
        "int",
        num(1),
    );
    check(
        "my down n = (if n == 0: n else: down (n - 1)) as int\ndown 3",
        "int",
        num(0),
    );
    check(
        "my e = []\nif true: 0 else: (e[0] as str)",
        "int | str",
        num(0),
    );
    check(
        "my e: list never = []\nmy a: never = e[0]\nif true: just 3 else: a",
        "opt int",
        Exit::Abort("index 0 out of bounds for length 0".into()),
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "my f x = x as int\nf false",
        "my xs = [true, 2]\nxs[1] as int",
        "my xs: list str = []\nxs[0] as int",
        "my f x = (if true: 1 else: x) as int\nf \"s\"",
        "false as int",
    ] {
        assert!(
            matches!(
                lib.compile_program(src.into()).unwrap_err().cause,
                yu_core::effect::nominal::syntax::Cause::Branch(
                    yu_core::recursive::branch::Error::Inconsistent
                )
            ),
            "{src}"
        );
    }
}

#[test]
fn a_captured_empty_call_still_requires_its_initializer_to_run_first() {
    use yu_core::effect::nominal::syntax::Cause;
    let lib = Prelude::standard().unwrap();
    for src in [
        "my e x = []\nmy before = read 0\nmy xs = e 1\nmy read i = xs[i]\nbefore",
        "my read i = xs[i]\nmy before = read 0\nmy xs = e 1\nmy e x = []\nbefore",
        "my before = xs[0]\nmy xs = e 1\nmy e x = []\nbefore",
        "my e x = []\nmy xs = e (read 0)\nmy read i = xs[i]\n1",
        "my e x = []\nmy before = left 0\nmy xs: list str = e 1\nmy left i = right i\nmy right i = if true: left i else: xs[i]\nbefore",
        "my e x = []\nmy before = read nil\nmy xs = e 1\nmy read v = case v: nil -> 7, just i -> xs[i]\nbefore",
        "my e x = []\nmy before = if false: read 0 else: 3\nmy xs = e 1\nmy read i = xs[i]\nbefore",
    ] {
        let err = lib.compile_program(src.into()).unwrap_err();
        assert_eq!(err.cause, Cause::BeforeInitialization("xs".into()), "{src}");
        assert_eq!(&src[err.range], "xs");
    }
}

#[test]
fn an_empty_value_can_be_forward_and_a_computed_capture_can_be_ready() {
    check(
        "my read i = xs[i]\nmy xs = e 1\nmy after = read 0\nmy e x = []\nmy ann: list int = xs\nafter",
        "int",
        Exit::Abort("index 0 out of bounds for length 0".into()),
    );
    check(
        "my e x = []\nmy before = read 0\nmy xs = []\nmy read i = if true: i else: xs[i]\nbefore",
        "int",
        num(0),
    );
    check(
        "my e x = []\nmy xs = e 1\nmy a = read 1\nmy b = read 2\nmy read i = if true: i else: xs[i]\na + b",
        "int",
        num(3),
    );
    check(
        "my e x = []\nmy xs = e (builtin::abort \"init\")\nmy ys = xs\nmy read i = ys[i]\nmy later = read 1\nmy a: list str = xs\nlater",
        "str",
        Exit::Abort("init".into()),
    );
}
