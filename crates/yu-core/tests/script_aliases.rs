#![cfg(feature = "syntax")]
//! §4.6. Primitive aliases erase to the same type at every use.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> Vec<String> {
    compile(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut Vec::new(), 100)
        .unwrap()
}

#[test]
fn annotations_use_the_primitive_lattice() {
    assert_eq!(run("type meters = int\nmy d: meters = 42\nd + 1"), ["43"]);
    assert_eq!(
        run("type length=meters\ntype meters=int\nmy xs:list length=[40,2]\nxs[0]+xs[1]"),
        ["42"]
    );
    assert_eq!(run("type flag=bool\nif (true as flag): 42 else: 0"), ["42"]);
    assert_eq!(run("type amount=frac\nmy x:amount=1/2\nx+x"), ["1/1"]);
    assert_eq!(run("type n=int\nmy g (a:n) (b:n):n=a+b\ng(40,2)"), ["42"]);
    for src in [
        "type n=int\nmy a:n=true\na",
        "type n=int\nmy f (arg:n)=arg+1\nf true",
        "type n=int\nmy xs:list n=[1]\nmy b:list bool=xs\n1",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn grouped_aliases_keep_the_same_scalar_and_unit_types() {
    let src = r#"type length = ((meters))
type meters = (int)
type answer = (())
act ping:
    our ask: answer -> answer
pub twice (x: length): meters = x + x
pub send() = ping::ask()
twice 21
catch send():
    ping::ask(), k -> k ()
    x -> x"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("twice".to_owned(), Some("int -> int".to_owned())),
            ("send".to_owned(), Some("() -> [ping] ()".to_owned())),
        ]
    );
    assert_eq!(code.run(&mut Vec::new(), 100).unwrap(), ["42", "()"]);
}

#[test]
fn alias_grouping_does_not_erase_tuples_or_resolve_cycles() {
    for src in [
        "type n = (int,)\nmy wrong : n = 7\nwrong",
        "type n = ((int, int))\nmy wrong : n = 7\nwrong",
        "type a = (b)\ntype b = ((a))\n0",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn both_role_paths_use_the_canonical_key() {
    let top = "type meters=int
type flag=bool
role Decode 'a:
    type value
    our a.decode: value
impl Decode meters:
    type value = flag
    our n.decode = n == 0
(0).decode";
    assert_eq!(run(top), ["true"]);
    let attached = "type key=int
type result=int
role Index 'table 'key:
    type item
    our table.lookup: 'key -> item
struct entry { x: int } with:
    impl Index(key, item = result):
        our row.lookup _ = row.x
my t = entry { x: 42 }
t.lookup 0";
    assert_eq!(run(attached), ["42"]);
}

#[test]
fn reject_duplicate_names_and_do_not_erase_nominal_declarations() {
    let e = compile("type meters=int\ntype meters=bool\n0")
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::Duplicate("meters".into()));
    for src in [
        "type a=b\ntype b=a\n0",
        "type a=a\n0",
        "type a=missing\n0",
        "type a\n0",
        "type a=list int\n0",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn a_long_chain_is_resolved_once_without_recursive_calls() {
    let mut src = String::new();
    for i in 0..1000 {
        src.push_str(&format!("type t{i}=t{}\n", i + 1));
    }
    src.push_str("type t1000=int\nmy x:t0=40\nmy y:t999=2\nx+y");
    assert_eq!(run(&src), ["42"]);
}

#[test]
fn unit_is_the_empty_tuple_in_effects_and_value_annotations() {
    let src = r#"type answer = empty
type empty = ()
type input = unit
act ping:
    our ask: input -> answer
our send(x: unit): [ping] answer = ping::ask x
our keep(x: ()): input = x
my v: input = ()
catch send (keep v):
    ping::ask(), k -> k ()
    x -> x"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("send".into(), Some("() -> [ping] ()".into())),
            ("keep".into(), Some("() -> ()".into())),
        ]
    );
    assert_eq!(code.run(&mut Vec::new(), 100).unwrap(), ["()"]);
    for src in [
        "my x: unit = {}",
        "my x: unit = ((),)",
        "type empty = ()\nmy x: empty = 1",
        "our f(): unit = 1",
        "my f(p: int -> unit) = p\nf 2",
        "my f(p: int -> unit) = p\nf {x: 2}",
    ] {
        assert!(
            matches!(
                compile(src),
                Err(Diagnostic {
                    cause: Cause::InconsistentTypes,
                    ..
                })
            ),
            "{src}"
        );
    }
}
