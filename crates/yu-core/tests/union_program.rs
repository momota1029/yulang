#![cfg(feature = "syntax")]
use yu_core::{
    effect::nominal::syntax::{Cause, Prelude},
    fatal::Exit,
    interval::Base,
    recursive::branch::{Error, Outcome, Program, Union, Value},
};

fn compile(src: &str) -> Program {
    Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap()
}

fn result(program: &Program) -> Union {
    program
        .signature(0)
        .unwrap()
        .apply(Union::atom(Base::Bool))
        .unwrap()
}

fn run(p: &Program) -> Exit<Outcome> {
    p.run(0, Value::Bit(false), 80).unwrap()
}

fn text(s: &str) -> Exit<Outcome> {
    Exit::Return(Outcome::Value(Value::Text(s.into())))
}

fn reject(src: &str) {
    let e = Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap_err();
    assert_eq!(e.cause, Cause::Branch(Error::Inconsistent), "{src}");
}

#[test]
fn never_is_the_identity_on_either_side_of_a_branch() {
    for src in [
        r#"if true: "ok" else: builtin::abort "unused""#,
        r#"if false: builtin::abort "unused" else: "ok""#,
        r#"case false: true -> builtin::abort "unused", false -> "ok""#,
        r#"case true: false -> builtin::abort "unused", true -> "ok""#,
    ] {
        let p = compile(src);
        assert_eq!(result(&p), Union::atom(Base::Str));
        assert_eq!(run(&p), text("ok"));
    }
    let p = compile(r#"if false: builtin::abort "first" else: builtin::abort "second""#);
    assert_eq!(result(&p), Union::NEVER);
    assert_eq!(run(&p), Exit::Abort("second".into()));
    reject(r#"if true: "ok" else: builtin::abort 1"#);
    reject(r#"builtin::abort (if true: "ok" else: 0)"#);
    reject("if 1: true else: false");
}

#[test]
fn a_user_function_can_shadow_a_prelude_projection() {
    let p = compile("my fail n = n + 1\nfail 41");
    assert_eq!(run(&p), Exit::Return(Outcome::Value(Value::Num(42.into()))));
    let p = compile(
        r#"my fail n = builtin::abort "stop"
my pick b = if b: "ok" else: fail 1
pick false"#,
    );
    assert_eq!(run(&p), Exit::Abort("stop".into()));
}

#[test]
fn joins_are_preserved_through_polymorphic_functions() {
    let src = r#"my id x = x
my pick b = if b: id 11 else: id "cat"
my n = id 3
my x = pick (n == 3)
id x"#;
    let p = compile(src);
    let id = p.signature(1).unwrap();
    assert!(id.forwards);
    assert_eq!(id.upper, Union::ALL);
    assert_eq!(id.lower, Union::NEVER);
    assert_eq!(
        result(&p),
        Union::atom(Base::Int).join(Union::atom(Base::Str))
    );
    assert_eq!(run(&p), Exit::Return(Outcome::Value(Value::Num(11.into()))));
    assert_eq!(p.run(2, Value::Bit(false), 2), Some(text("cat")));
    assert_eq!(p.run(2, Value::Num(0.into()), 2), None);
    reject(&src.replace("\nid x", "\nid (x + 1)"));
}

#[test]
fn abort_takes_a_string_expression_and_preserves_evaluation_order() {
    let p = compile(
        r#"my die message = builtin::abort message
my id x = x
my a = id 42
my b = die "failed at %{id a}"
die "not reached""#,
    );
    let die = p.signature(1).unwrap();
    assert_eq!(die.upper, Union::atom(Base::Str));
    assert_eq!(die.lower, Union::NEVER);
    assert!(!die.forwards);
    assert_eq!(result(&p), Union::NEVER);
    assert_eq!(run(&p), Exit::Abort("failed at 42".into()));
    reject("my die m = builtin::abort m\ndie true");
    reject("my unused _ = builtin::abort false\n42");
    let p = compile(
        r#"my die msg = builtin::abort msg
die (die "inside")"#,
    );
    assert_eq!(result(&p), Union::NEVER);
    assert_eq!(run(&p), Exit::Abort("inside".into()));
}

#[test]
fn both_paths_share_the_recursive_group_and_only_one_runs() {
    let src = r#"my even n = if n == 0: "even" else: odd (n - 1)
my odd n = if n == 0: builtin::abort "odd" else: even (n - 1)
my choose n = case n == 0: true -> even 2, false -> even n
choose 4"#;
    let p = compile(src);
    assert_eq!(result(&p), Union::atom(Base::Str));
    assert_eq!(run(&p), text("even"));
    assert_eq!(
        p.run(1, Value::Num(9.into()), 10),
        Some(Exit::Abort("odd".into()))
    );
    assert_eq!(
        p.run(1, Value::Num(9.into()), 9),
        Some(Exit::Return(Outcome::Timeout))
    );
    reject(&src.replace("odd (n - 1)", "odd true"));
}

#[test]
fn nested_non_tail_calls_and_interpolated_strings_resume_at_the_next_instruction() {
    let p = compile(
        r#"my sum n = if n == 0: 0 else: n + (sum (n - 1))
my desc x = "sum %{x} is %{sum x}"
my n = sum 3
my n = n - 1
desc n"#,
    );
    assert_eq!(run(&p), text("sum 5 is 15"));
    assert_eq!(
        p.run(1, Value::Num(10000.into()), 10001),
        Some(Exit::Return(Outcome::Value(Value::Num(50005000.into()))))
    );
}

#[test]
fn a_formatted_field_constrains_the_parameter_before_specialization() {
    let p = compile(
        r#"my show n = "%+#08x{n}"
show 255"#,
    );
    assert_eq!(result(&p), Union::atom(Base::Str));
    assert_eq!(run(&p), text("+0x000ff"));
    let image = p.into_image().link().unwrap();
    assert_eq!(image.run(0, Value::Bit(false), 80), Some(text("+0x000ff")));
    reject(
        r#"my show n = "%X{n}"
show true"#,
    );
}
