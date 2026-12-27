#![cfg(feature = "syntax")]

use yu_core::{
    effect::nominal::syntax::{
        Cause, Prelude,
        local::{Bindings, Program},
    },
    interval::{
        Base::{Bool, Int},
        Problem,
        Term::{Any, Atom, Hole},
        View,
    },
    mono::{
        Code, Entry, Instr, Operand, Outcome,
        Value::{Bit, Num},
    },
};

const LIB: &str = include_str!("../../../lib/std/prelude.yu");

fn names() -> Bindings<'static> {
    Bindings {
        family: "var",
        handler: "run",
        factory: "var_ref",
        reader: "get",
    }
}

fn compile(src: &str) -> Result<Program, Cause> {
    Prelude::standard()
        .unwrap()
        .local(names(), 8)?
        .compile(src.into(), Any, Problem::default())
        .map_err(|e| e.cause)
}

#[test]
fn aliases_share_the_same_state_and_the_generated_code_has_no_handler() {
    let src = "my $a = 7\nmy &b = &a\nmy &c = &b\n&b = 42\n&c.run (\\x -> x)\n&a.get()";
    let p = compile(src).unwrap();
    assert_eq!(p.visits, 5);
    assert_eq!(p.image.entries, vec![Entry::IntInt(0)]);
    assert_eq!(
        p.image.code,
        vec![(0, Code::One(Instr::Ret(Operand::Const(42.into()))))]
    );
    let program = p.image.link().unwrap();
    assert_eq!(program.run(0, p.initial, 1), Outcome::Ok(Num(42.into())));
    #[cfg(feature = "jit")]
    assert_eq!(
        program.jit().unwrap().run(0, Num(123.into()), 1),
        Outcome::Ok(Num(42.into()))
    );
    let p = compile("my $a = true\n$a").unwrap();
    assert_eq!(p.visits, 1);
    assert_eq!(p.image.entries, vec![Entry::BoolBool(0)]);
    let program = p.image.link().unwrap();
    for b in [false, true] {
        assert_eq!(program.run(0, Bit(b), 1), Outcome::Ok(Bit(b)));
    }
}

#[test]
fn a_wide_store_does_not_erase_the_known_result_kind() {
    let text = "my $x = 3\n&x.run \\_ -> true\n$x";
    let p = compile(text).unwrap();
    assert!(matches!(p.solution.get(8).view(), View::Any));
    assert_eq!(p.image.entries, vec![Entry::IntBool(0)]);
    assert_eq!(
        p.image.link().unwrap().run(0, p.initial, 1),
        Outcome::Ok(Bit(true))
    );
    let module = Prelude::standard().unwrap().local(names(), 8).unwrap();
    for target in [Int, Bool] {
        let mut base = Problem::default();
        base.inequalities.push((Hole(9), Atom(target)));
        let err = module.compile(text.into(), Hole(9), base).err().unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn the_arm_controls_the_store_and_a_bare_resumption_exposes_later_requests() {
    let text = "my $a = 9\n&a = 2\n$a";
    let keep = Prelude::load(LIB.replace("run w: k()", "run v: k()").into()).unwrap();
    let p = keep
        .local(names(), 0)
        .unwrap()
        .compile(text.into(), Any, Problem::default())
        .unwrap();
    assert_eq!(
        p.image.link().unwrap().run(0, p.initial, 1),
        Outcome::Ok(Num(9.into()))
    );
    let shallow = Prelude::load(LIB.replace("run w: k()", "k()").into()).unwrap();
    let err = shallow
        .local(names(), 0)
        .unwrap()
        .compile(text.into(), Any, Problem::default())
        .err()
        .unwrap();
    assert!(matches!(err.cause, Cause::Unhandled(_)));
    let denied = LIB.replace("x: [_] 'r", "x: 'r");
    assert!(Prelude::load(denied.into()).is_err());
}

#[test]
fn arbitrary_library_names_do_not_affect_specialization() {
    let source = LIB
        .replace("var_ref", "create")
        .replace("var 'a", "cell 'a")
        .replace("ref ", "box ")
        .replace("run", "change")
        .replace("get", "look")
        .replace("set", "write")
        .replace("sub", "escape")
        .replace("return", "quit");
    let lib = Prelude::load(source.into()).unwrap();
    let names = Bindings {
        family: "cell",
        handler: "change",
        factory: "create",
        reader: "look",
    };
    let p = lib
        .local(names, 0)
        .unwrap()
        .compile(
            "my $x = 7\n&x.change \\_ -> 66\n&x.look()".into(),
            Any,
            Problem::default(),
        )
        .unwrap();
    assert_eq!(
        p.image.link().unwrap().run(0, p.initial, 1),
        Outcome::Ok(Num(66.into()))
    );
}

#[test]
fn missing_effects_invalid_bodies_and_free_names_cannot_be_hidden_by_elimination() {
    for source in [
        LIB.replace("['e, 'f]", "['e]"),
        LIB.replace("['e, 'f]", "['f]"),
        LIB.replace("['f] 'a", "['e] 'a"),
    ] {
        let lib = Prelude::load(source.into()).unwrap();
        assert_eq!(
            lib.local(names(), 0).err(),
            Some(Cause::InvalidConstruction)
        );
    }
    let missing = LIB.replace("sub::return a", "sub::unknown a");
    assert_eq!(
        Prelude::load(missing.into())
            .unwrap()
            .local(names(), 0)
            .err(),
        Some(Cause::Unknown("unknown".into()))
    );
    for source in [
        LIB.replace("k v", "k()"),
        LIB.replace("x: [_] 'r", "run: [_] 'r")
            .replace("catch x:\n        get", "catch run:\n        get"),
        LIB.replace("k()", "k w"),
        LIB.replace("k v", "bad v"),
        LIB.replace("set:f get()", "set get()"),
        LIB.replace("set:f get()", "set:f get(1)"),
        LIB.replace("set:f get()", "set(f(get(), get()))"),
        LIB.replace("set:f get()", "set:other get()"),
        LIB.replace("return a, _ -> a", "return a, k -> k a"),
        LIB.replace("return a, _ -> a", "return a, _ -> missing"),
    ] {
        assert!(Prelude::load(source.into()).is_err());
    }
    for source in [
        "my $x = 1\nmy &y = &z\n$y",
        "my $x = 1\n&z = 7\n$x",
        "my $x = 1\n&x.unknown \\_ -> 1\n$x",
        "my $x = 1\n&x.run \\_ -> other\n$x",
        "my $x = 1\n$z",
        "my x = 1\n$x",
    ] {
        assert!(compile(source).is_err(), "{source}");
    }
}

#[test]
fn repeated_identity_updates_retain_a_single_input_instruction() {
    let updates = "&r.run (\\v -> v)\n".repeat(128);
    let p = compile(&format!("my $r = 1\n{updates}$r")).unwrap();
    assert_eq!(p.visits, 257);
    assert_eq!(
        p.image.code,
        vec![(0, Code::One(Instr::Ret(Operand::Input)))]
    );
}

#[test]
fn explicit_handler_and_binding_sugar_emit_the_same_entry() {
    let direct = compile("&a::run 7 (\\&a -> { my &b = &a; &b = 42; $a })").unwrap();
    let short = compile("my $a = 7; my &b = &a; &b = 42; $a").unwrap();
    assert_eq!(direct.image, short.image);
    assert_eq!(direct.initial, short.initial);
    assert_eq!(direct.visits, short.visits);
    let bare = compile("&a::run 7 (\\&a -> $a)").unwrap();
    assert_eq!(bare.image, compile("my $a = 7; $a").unwrap().image);
    assert!(compile("&a::missing 7 (\\&a -> $a)").is_err());
    assert!(compile("&a::run 7 (\\&a -> $missing)").is_err());
}

#[test]
fn explicit_handler_label_does_not_bind_a_second_reference() {
    let p = compile(r"&outer::run 7 (\&r -> { &r = 42; $r })").unwrap();
    let short = compile("my $r = 7; &r = 42; $r").unwrap();
    assert_eq!(p.image, short.image);
    assert_eq!(p.initial, short.initial);
    assert!(compile(r"&outer::run 7 (\&r -> $outer)").is_err());
}

#[test]
fn reference_wrappers_recognize_equivalent_single_argument_calls() {
    for body in [
        "set (f (get()))",
        "set:f get()",
        "set:f:get()",
        "set(f get())",
        "set f(get())",
        "set(f(get(())))",
        "set:f:get ()",
    ] {
        let source = LIB.replace("set:f get()", body);
        let lib = Prelude::load(source.into()).unwrap_or_else(|e| panic!("{body}: {e:?}"));
        let p = lib
            .local(names(), 0)
            .unwrap()
            .compile(
                "my $x = 7\n&x = 23\n&x.get()".into(),
                Any,
                Problem::default(),
            )
            .unwrap();
        assert_eq!(
            p.image.link().unwrap().run(0, p.initial, 1),
            Outcome::Ok(Num(23.into())),
            "{body}"
        );
    }
}

#[test]
fn the_constructor_and_reader_preserve_the_callback_argument_in_other_call_styles() {
    for (make, read) in [
        (
            r"ref({ run: \f -> set:f get() })",
            r"r.run(\a -> sub::return(a))",
        ),
        (
            r"ref: { run: \f -> set:f get() }",
            r"r.run: \a -> sub::return:a",
        ),
    ] {
        let source = LIB
            .replace(r"ref { run: \f -> set:f get() }", make)
            .replace(r"r.run \a -> sub::return a", read);
        Prelude::load(source.into())
            .unwrap()
            .local(names(), 0)
            .unwrap();
    }
}
