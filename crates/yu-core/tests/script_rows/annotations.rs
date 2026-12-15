//! §4.2. Declared value types survive generalization and reopening.
//! T3 checks the body without fixing the effect row.
use super::*;

#[test]
fn a_final_binding_checks_its_initializer_and_returns_unit() {
    for (body, ty, stdout) in [
        ("my y=x", "any -> ()", ""),
        ("my y:int=x", "int -> ()", ""),
        ("x; my y=1", "any -> ()", ""),
        ("my y=say 1", "any -> [out] ()", "1\n"),
    ] {
        let src = format!("our end x={{{body}}}\nend 3");
        check(&src, &[("end", ty)]);
        let mut out = Vec::new();
        assert_eq!(compile(&src).run(&mut out, 128).unwrap(), ["()"]);
        assert_eq!(out, stdout.as_bytes());
    }
}

#[test]
fn both_sides_of_an_arrow_expose_the_converted_value() {
    let src = "our constant x: float = 1
our identity (x:float) = x
our widen (x:int):float = x
our a () = constant true
our b () = identity 2
our c () = widen 3
a()
b()
c()";
    check(
        src,
        &[
            ("constant", "any -> float"),
            ("identity", "float -> float"),
            ("widen", "int -> float"),
            ("a", "() -> float"),
            ("b", "() -> float"),
            ("c", "() -> float"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["1.0", "2.0", "3.0"]
    );
}

#[test]
fn a_record_result_checks_its_fields_and_hides_the_extra_width() {
    let src = "our wrap x: {x:float} = {x:x,y:2}
our out () = (wrap 1).x
out()";
    check(
        src,
        &[("wrap", "float -> {x: float}"), ("out", "() -> float")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1.0"]);
}

#[test]
fn computation_and_callback_rows_survive_a_scalar_cast() {
    let src = "act ask:
    our get: () -> int
our lift (a: [ask] int): [ask] float = a
our via () = lift (ask::get())
our call (g: int -> [ask] float) = g 1
our get x = ask::get()
our invoked () = call get
our pure () = call (\\x -> x)
catch via(): ask::get(), k -> k 1
catch invoked(): ask::get(), k -> k 2
pure()";
    check(
        src,
        &[
            ("lift", "int ['r[ask]] -> ['r] float"),
            ("via", "() -> [ask] float"),
            ("call", "(int -> ['e[ask]] float) -> ['e] float"),
            ("get", "any -> [ask] int"),
            ("invoked", "() -> [ask] float"),
            ("pure", "() -> float"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["1.0", "2.0", "1.0"]
    );
}

#[test]
fn the_check_survives_removing_the_alias_from_the_result() {
    let prelude = Prelude::standard().unwrap();
    for src in [
        "our bad (x:float): int = x",
        "our bad (x:float) = if x: 1 else: 0",
        "our widen x:float = x\nour bad () = widen true",
        "our widen x:float = 1\nour narrow (n:int) = n\nour bad () = narrow (widen true)",
        "our widen x:{x:float} = {x:x,}\nour bad () = widen true",
    ] {
        let e = prelude.compile_script(src.into()).err().expect(src);
        assert_eq!(e.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn an_expression_annotation_constrains_the_whole_value_and_preserves_its_row() {
    let src = "type flag=bool
act ask:
    our get: () -> int
our read () = (ask::get() as float)
our widen x = (x as float)
if (true as flag): widen 42 else: 0.0
(1 + 2 as float)
([] as list int)
catch read(): ask::get(), k -> k 8";
    check(
        src,
        &[("read", "() -> [ask] float"), ("widen", "float -> float")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["42.0", "3.0", "[]", "8.0"]
    );
    let prelude = Prelude::standard().unwrap();
    for bad in [
        "our bad x y = (true as int)",
        "our bad x y = {(true as int); 0}",
    ] {
        let err = prelude.compile_script(bad.into()).err().expect(bad);
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn interpolation_checks_every_field_before_specialization() {
    let src = r#"act ask:
    our get: () -> int
our show_value x = "value=%{x}"
our hex n = "%x{n}=%X{ask::get()}"
catch hex 15: ask::get(), k -> k 14"#;
    check(
        src,
        &[
            ("show_value", "'a -> str where 'a: Display"),
            ("hex", "int -> [ask] str"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["\"f=E\""]);
    let bad = r#"my unused x y = "%x{false}""#;
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}
