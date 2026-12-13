#![cfg(feature = "syntax")]
use yu_core::{
    effect::nominal::syntax::{Cause, Prelude},
    fatal::Exit,
    interval::Base,
    recursive::branch::{Error, Image, Outcome, Program, Value},
};

fn compile(src: &str) -> Program {
    Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
}

fn check(src: &str, ty: &str, depth: usize, expected: Exit<Outcome>) {
    let p = compile(src);
    assert_eq!(
        p.image().result_type(0, Base::Bool).as_deref(),
        Some(ty),
        "{src}"
    );
    let loaded = serde_json::from_slice::<Image>(&serde_json::to_vec(p.image()).unwrap())
        .unwrap()
        .link()
        .unwrap();
    for _ in 0..2 {
        assert_eq!(
            p.run(0, Value::Bit(false), depth).as_ref(),
            Some(&expected),
            "{src}"
        );
        assert_eq!(
            loaded.run(0, Value::Bit(false), depth).as_ref(),
            Some(&expected),
            "{src}"
        );
    }
}

fn num(n: i32) -> Exit<Outcome> {
    Exit::Return(Outcome::Value(Value::Num(n.into())))
}

#[test]
fn two_reads_at_the_recursion_limit_do_not_reenter_an_initializer() {
    let src = "my down n = if n == 0: x + x else: down (n - 1)\nmy x = 20 + 1\nmy answer = down 2\nanswer";
    check(src, "int", 3, Exit::Return(Outcome::Timeout));
    check(src, "int", 4, num(42));
    let program = compile(src);
    // An external call must still evaluate answer first.
    assert_eq!(
        program.run(1, Value::Num(0.into()), 1),
        Some(Exit::Return(Outcome::Timeout))
    );
    let direct = compile("my down n = if n == 0: x + x else: down (n - 1)\nmy x = 20 + 1\ndown 0");
    assert_eq!(direct.run(1, Value::Num(0.into()), 1), Some(num(42)));
    assert!(program.run(2, Value::Bit(false), 4).is_none());
    let json = serde_json::to_value(program.image()).unwrap();
    assert_eq!(json["initializers"], 2);
    assert_eq!(
        json["bodies"][1]["code"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|x| x.get("Capture").is_some())
            .count(),
        2
    );
}

#[test]
fn captures_keep_the_lexical_declaration_and_do_not_leak_a_parameter() {
    check(
        "my x = 3 + 1\nmy f i = x + i\nmy x = x + 5\nmy g x = f x\ng x",
        "int",
        3,
        num(13),
    );
    check("my x = 1 + 1\nmy f i = [x, i][1]\nf 7", "int", 2, num(7));
    check(
        "my x = 1 + 1\nmy a i = if i == 0: x else: b (i - 1)\nmy b i = a i\na 1",
        "int",
        4,
        num(2),
    );
}

#[test]
fn unfinished_initializers_are_rejected_even_through_dead_arms() {
    for src in [
        "my x = f 1\nmy f n = x + n\nx",
        "my f n = g n\nmy v = f 0\nmy x = 1 + 2\nmy g n = if true: n else: x\nv",
        "my f n = if true: 1 else: g n\nmy v = f 2\nmy g n = if true: f n else: x\nmy x = 2 + 1\nv",
        "my k = use_x nil\nmy x = 1 + 2\nmy use_x v = case v: nil -> 0, just i -> x\nk",
    ] {
        let e = Prelude::standard()
            .unwrap()
            .compile_program(src.into())
            .unwrap_err();
        assert_eq!(e.cause, Cause::BeforeInitialization("x".into()), "{src}");
        assert_eq!(&src[e.range], "x");
    }
}

#[test]
fn the_whole_result_union_reaches_every_use() {
    let init = "my whole = if true: 0 else: \"other\"\n";
    check(
        &format!("{init}my get x = whole\nget false"),
        "int | str",
        2,
        num(0),
    );
    let broken = format!("{init}my get x = whole + 1\n0");
    let err = Prelude::standard()
        .unwrap()
        .compile_program(broken.into())
        .unwrap_err();
    assert_eq!(err.cause, Cause::Branch(Error::Inconsistent));
}

#[test]
fn lists_and_aliases_share_initialized_cells_across_frames() {
    check(
        "my f i = ys[i]\nmy xs = [20, 22]\nmy ys = xs\nmy v = f 1\nv + xs[0]",
        "int",
        2,
        num(42),
    );
    check(
        "my pair i = [1, i]\nmy xs = pair 31\nmy read i = xs[i]\nread 1",
        "int",
        2,
        num(31),
    );
    check(
        "my xs = [5]\nmy read i = xs[i]\nmy a = read 0\nmy b = a + 1\nmy c = b + 2\nmy d = c + 3\nd",
        "int",
        2,
        num(11),
    );
    check(
        "my f i = xs[i]\nmy xs = [7, \"a\"]\nf 0",
        "int | str",
        2,
        num(7),
    );
    check(
        "my xs = [7]\nmy f i = xs[i]\nf 1",
        "int",
        2,
        Exit::Abort("index 1 out of bounds for length 1".into()),
    );
}

#[test]
fn fatal_initializers_run_in_source_order_even_when_unused() {
    check(
        "my first = builtin::abort \"first\"\nmy second = builtin::abort \"second\"\nmy read i = second\n0",
        "int",
        1,
        Exit::Abort("first".into()),
    );
}

#[test]
fn captures_cross_case_arms_and_closed_effect_calls() {
    check(
        "my pair = just (20 + 1)\nmy f i = case pair: nil -> 0, just x -> x + x\nf true",
        "int",
        3,
        num(42),
    );
    check(
        "my x = 7 + 1\ncase just 2: nil -> 0, just i -> x + i",
        "int",
        2,
        num(10),
    );
    let src = "act ask:
    our run(x: [ask] _) = catch x:
        ask::choose true, k -> k(7)
        v -> v
    our finish(x: [_] _) = catch x:
        choose b, _ -> 8
    our choose: bool -> int
my f b = ask::choose b
my x = (f true).run.finish
my read i = x + i
read 35";
    check(src, "int", 3, num(42));
}

#[test]
fn aliases_and_separate_functions_see_the_same_element_bounds() {
    let src = "my left i = xs[i]\nmy xs = [1, 2]\nmy ys = xs\nmy right i = ys[i]\nmy z = left 0\nz + (right 1)";
    check(src, "int", 2, num(3));
    let mixed = src.replace("[1, 2]", "[1, true]");
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_program(mixed.into())
            .unwrap_err()
            .cause,
        Cause::Branch(Error::Inconsistent)
    );
    check(
        "my read i = a[i]\nmy e = []\nmy a: list int = e\nmy b: list str = e\nread 0",
        "int",
        2,
        Exit::Abort("index 0 out of bounds for length 0".into()),
    );
}

#[test]
fn ordinary_local_bindings_do_not_allocate_private_entries() {
    let p = compile("my id x = x\nmy v = id 7\nv");
    let file = serde_json::to_value(p.image()).unwrap();
    assert!(file.get("initializers").is_none());
    assert_eq!(file["bodies"].as_array().unwrap().len(), 2);
}
