//! §6.1. A unary role can expose methods with different arities.
//! Their ordinary arguments never select a dictionary.
use super::*;

const RENDER: &str = "act ask:
    our get: int -> int
role Render 'a:
    our a.write: str -> str
    our a.count: list int -> [ask] int
    our a.name: str
struct tag {prefix:str}
impl tag: Render:
    our t.write s = t.prefix + s
    our t.count xs = ask::get (case xs: [] -> 0, [x, ..] -> x)
    our t.name = t.prefix
our emit t = t.write
our number t = t.count
my t = tag {prefix:\"ok:\"}";

#[test]
fn separate_arguments_from_the_receiver_and_delay_the_effect() {
    let src =
        format!("{RENDER}\n(emit t \"yes\", t.name, catch number t [2,3]: ask::get x,k -> k x)");
    check(
        &src,
        &[
            ("emit", "'a -> str -> str where 'a: Render"),
            ("number", "'a -> list int -> [ask] int where 'a: Render"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 20).unwrap(),
        ["(\"ok:yes\", \"ok:\", 2)"]
    );
}

#[test]
fn ordinary_arguments_do_not_become_associated_inputs() {
    let src = "act ask:
    our get: int -> int
role Inspect 'a:
    type value
    type eff
    our a.inspect: int -> [eff] value
struct box {v:int}
impl Inspect box:
    type value=int
    type eff=[ask]
    our b.inspect n = ask::get (n+b.v)
our inspect_later b = b.inspect
our probe () = inspect_later (box {v:5}) 6
catch probe(): ask::get n,k -> k n";
    check(
        src,
        &[
            (
                "inspect_later",
                "'a -> int -> ['e] 'b where 'a: Inspect(value = 'b, eff = 'e)",
            ),
            ("probe", "() -> [ask] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 20).unwrap(), ["11"]);
}

#[test]
fn check_the_unused_member_and_the_unused_caller() {
    for src in [
        format!("{RENDER}\nour bad x = x.write true"),
        format!("{RENDER}\nour bad () = emit t false"),
        format!("{RENDER}\nour bad () = number t [true]"),
        RENDER.replace("t.prefix + s", "s + 1"),
        RENDER.replace("t.prefix + s", "ask::get 1"),
    ] {
        let error = Prelude::standard()
            .unwrap()
            .compile_script(src.clone().into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn require_the_declared_number_of_arguments() {
    for src in [
        RENDER.replace("t.write s =", "t.write ="),
        RENDER.replace("t.name =", "t.name ignored ="),
    ] {
        assert_eq!(
            Prelude::standard()
                .unwrap()
                .compile_script(src.into())
                .err()
                .unwrap()
                .cause,
            Cause::Arity
        );
    }
}

#[test]
fn a_unit_argument_still_requires_application_on_a_scalar_receiver() {
    let src = "role Read 'a:
    our a.read: () -> int
impl int: Read:
    our n.read _ = n
our read_value x = x.read()
read_value 7";
    check(src, &[("read_value", "'a -> int where 'a: Read")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 20).unwrap(), ["7"]);
}

#[test]
fn index_keeps_every_conflicting_declaration_in_source_order() {
    let prefix = "role Read 'a:
    our a.read: int -> int
struct box {v:int}
impl box: Read:
    our x.read n = x.v
impl int: Read:
    our x.read n = n
impl box: Read:
    our x.read n = n
impl str: Read:
    our x.read n = 9
impl box: Read:
    our x.read n = n + x.v
our f x = x.read 2";
    assert_eq!(
        compile(&format!("{prefix}\nf 3"))
            .run(&mut Vec::new(), 20)
            .unwrap(),
        ["2"]
    );
    let source = format!("{prefix}\nf (box {{v:1}})");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(source.clone().into())
        .err()
        .unwrap();
    let candidates = source
        .match_indices("impl box: Read:")
        .map(|(start, _)| {
            let i = start + source[start..].find("read n").unwrap();
            ("Read.read".into(), i..i + 4)
        })
        .collect();
    assert_eq!(
        error.cause,
        Cause::AmbiguousImpl {
            method: "read".into(),
            candidates
        }
    );
}

#[test]
fn method_block_shares_a_computed_local_and_preserves_its_projected_row() {
    let defs = "act ask:
    our get: int -> int
role Inspect 'a:
    type value
    type eff
    our a.inspect: int -> [eff] value
struct box {v:int}
impl Inspect box:
    type value=int
    type eff=[ask]
    our b.inspect n =
        my p = ask::get (n+b.v)
        my twice = p+p
        twice+1";
    let src = format!(
        "{defs}
our inspect_later b = b.inspect
our probe () = inspect_later (box {{v:5}}) 6
catch probe(): ask::get n,k -> k n"
    );
    check(
        &src,
        &[
            (
                "inspect_later",
                "'a -> int -> ['e] 'b where 'a: Inspect(value = 'b, eff = 'e)",
            ),
            ("probe", "() -> [ask] int"),
        ],
    );
    // A second request would escape the shallow handler.
    assert_eq!(compile(&src).run(&mut Vec::new(), 20).unwrap(), ["23"]);
    let lib = Prelude::standard().unwrap();
    for bad in [
        defs.replace("type eff=[ask]", "type eff=[]"),
        defs.replace("twice+1", "false"),
        defs.replace("type eff=[ask]", "type eff=[]")
            .replace("twice+1", "1"),
    ] {
        assert_eq!(
            lib.compile_script(bad.clone().into()).err().unwrap().cause,
            Cause::InconsistentTypes
        );
        assert_eq!(
            lib.inspect_script(bad.into()).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
}
