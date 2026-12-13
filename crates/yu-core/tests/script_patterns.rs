#![cfg(feature = "syntax")]
//! §2.1 and §3b.5. Check names at the owning scope and project one value.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|d| panic!("{src}: {d:?}"));
    let mut out = Vec::new();
    let values = code.run(&mut out, 100).unwrap();
    (values, String::from_utf8(out).unwrap())
}

#[test]
fn public_names_survive_private_shadowing_for_duplicate_detection() {
    for source in [
        "pub a=1\npub a=2\na",
        "our a=1\nour a=2\na",
        "pub a=1\nmy a=3\nour a=2\na",
        "our f a b = a+b\npub f a = a\n0",
        "pub (a, b) = (0,1)\npub a = 2\na",
    ] {
        let err = compile(source).err().unwrap();
        let name = source[err.range].trim();
        assert!(matches!(name, "a" | "f"));
        assert_eq!(err.cause, Cause::Duplicate(name.into()));
    }
    assert_eq!(run("my a=1\nmy a=a+1\na").0, ["2"]);
    assert_eq!(run("pub a=1\nmy a=a+1\na").0, ["2"]);
    assert_eq!(run("pub f a = a\nour g a = a\nf (g 42)").0, ["42"]);
}

#[test]
fn products_bind_in_module_block_and_parameter_positions() {
    for src in [
        "my (a,b)=(1,2)\na+b",
        "my y = {my (a,b) = (1,2); a+b}\ny",
        "my f (x,y) = x+y\nf (1,2)",
        "my f ((_,x),y) = x+y\nf ((7,1),2)",
    ] {
        assert_eq!(run(src).0, ["3"]);
    }
    assert_eq!(run("my {x,y} = {x:2,y:3}\nx+y").0, ["5"]);
    assert_eq!(
        run("my {x:a,y:(b,c), ..r} = {x:2,y:(3,4)}\na+b+c+r.x").0,
        ["11"]
    );
    assert_eq!(run("my {x:a = 4, y = a + 2} = {}\na+y").0, ["10"]);
    assert_eq!(run("my (x,y): (int, int) = (1,2)\nx+y").0, ["3"]);
}

#[test]
fn evaluate_rhs_once_before_shadowing_and_skip_present_defaults() {
    let (roots, out) = run("my a = 10
my (a, (b,_)) = ({say 1;1},({say 2;a},0))
my {x = ({say 3;20}), y = x+b} = {x:2,}
(a,b,x,y)");
    assert_eq!(roots, ["(1, 10, 2, 12)"]);
    assert_eq!(out, "1\n2\n");
}

#[test]
fn duplicate_binders_and_wrong_shapes_are_errors() {
    for src in [
        "my (a,(_,a)) = (1,(2,3))\na",
        "my {x:a,y:a} = {x:1,y:2}\na",
        "my bad (a,a) = 0\n42",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::Duplicate("a".into())
        );
    }
    for src in [
        "my (x,y) = (1,2,3)",
        "my (x,y) = 1",
        "my {x,y} = {x:1,}",
        "my (true,y) = (true,2)",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}
