#![cfg(feature = "syntax")]
//! Open type inference must work before there is a single runtime call.
use std::{
    io::Write,
    process::{Command, Stdio},
};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::Script};

fn compile(source: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
}

fn check(source: &str, expected: &[(&str, &str)]) {
    let script = compile(source);
    let schemes: Vec<_> = script
        .schemes()
        .iter()
        .map(|(n, s)| (n.as_str(), s.to_string()))
        .collect();
    let want: Vec<_> = expected.iter().map(|&(n, s)| (n, s.to_owned())).collect();
    assert_eq!(schemes, want, "{source}");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    let want: Vec<_> = expected
        .iter()
        .map(|&(n, s)| (n.to_owned(), Some(s.to_owned())))
        .collect();
    assert_eq!(types, want, "{source}");
}

const APPLY: &str = "('a -> ['e] 'b) -> 'a -> ['e?] 'b";
const TWICE: &str = "(('a | 'b) -> ['e] 'b) -> 'a -> ['e?] 'b";
const SOURCE: &str = "our apply f x = f x\nour twice f x = f (f x)";

#[test]
fn open_before_specialization() {
    check(SOURCE, &[("apply", APPLY), ("twice", TWICE)]);
    check(
        "pub once(k,y)=k(y)\nour thrice h z=h(h(h z))",
        &[("once", APPLY), ("thrice", TWICE)],
    );
    let src = format!("{SOURCE}\nmy id x=x\ntwice id 3\napply id true");
    check(&src, &[("apply", APPLY), ("twice", TWICE)]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 20).unwrap(),
        ["3", "true"]
    );
}

const OPS: &str = "act tick:
    our inc: int -> int
act log:
    our echo: str -> str
my number x = tick::inc x
my message x = log::echo x
";

#[test]
fn value_and_latent_parameters_open_together() {
    check(
        &format!(
            "{OPS}my call f x = f x
our one x = call number x
our two x = call message x
our partial x = call x
our combined x = call number (call number x)
our caller f x = f (tick::inc x)
our separate f g x = call f (call g x)"
        ),
        &[
            ("one", "int -> [tick] int"),
            ("two", "str -> [log] str"),
            ("partial", APPLY),
            ("combined", "int -> [tick] int"),
            ("caller", "(int -> ['e] 'a) -> int -> ['e?, tick] 'a"),
            (
                "separate",
                "('a -> ['e] 'b) -> ('c -> ['e1] 'a) -> 'c -> ['e?, 'e1?] 'b",
            ),
        ],
    );
}

#[test]
fn reject_impossible_callback_even_if_never_run() {
    let src = format!("{OPS}my call f x=f x\nour bad x=call number true");
    let e = Prelude::standard()
        .unwrap()
        .compile_script(src.clone().into())
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::InconsistentTypes);
    assert_eq!(&src[e.range], "call number true");
}

#[test]
fn recursive_component_shares_ports_and_generalizes_for_the_next_user() {
    for defs in [
        "my left f x = right f x\nmy right f x = if true: f x else: left f x",
        "my right f x = if true: f x else: left f x\nmy left f x = right f x",
    ] {
        check(
            &format!("{OPS}our a x = right number x\n{defs}\nour b x = left message x"),
            &[("a", "int -> [tick] int"), ("b", "str -> [log] str")],
        );
    }
}

#[test]
fn inspection_uses_the_definition_environment() {
    check(
        "our call f x=f x\nmy call f x=x\nour copy f x=call f x",
        &[("call", APPLY), ("copy", "any -> 'a -> 'a")],
    );
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script("our self_apply x=x x".into())
        .unwrap();
    assert_eq!(types, [("self_apply".to_owned(), None)]);
}

#[test]
fn cli_does_not_run_the_script_when_showing_types() {
    let mut p = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["check", "--types", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(p.stdin.take().unwrap(), "{SOURCE}\nsay 5").unwrap();
    let out = p.wait_with_output().unwrap();
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        format!("apply: {APPLY}\ntwice: {TWICE}\n")
    );
}

#[test]
fn signed_instances_keep_origin_and_strict_computations_separate() {
    use yu_core::effect::{Mark, infer::Row};
    let script = compile(SOURCE);
    let callback: Row = [-7, -1, 0, 1, 17]
        .map(|n| Mark {
            parent: 7,
            op: 2,
            weight: vec![n, 0, -3],
        })
        .into();
    let pure = Row::new();
    let first: Row = [Mark {
        parent: 7,
        op: 2,
        weight: vec![],
    }]
    .into();
    let second: Row = [Mark {
        parent: 7,
        op: 1,
        weight: vec![],
    }]
    .into();
    for (_, scheme) in script.schemes() {
        let rows = std::slice::from_ref(&callback);
        let half = scheme.activate(rows, std::slice::from_ref(&first)).unwrap();
        assert_eq!(half.steps, std::slice::from_ref(&first));
        let full = scheme
            .activate(rows, &[first.clone(), second.clone()])
            .unwrap();
        assert!(full.protected[0].iter().all(|x| x.weight[0] == 1));
        assert_eq!(full.protected[0].len(), 5);
        assert_eq!(full.steps[0], first);
        assert_eq!(full.steps[1], &callback | &second);
        assert_eq!(
            scheme
                .activate(std::slice::from_ref(&pure), &[pure.clone(), pure.clone()])
                .unwrap()
                .steps,
            [pure.clone(), pure.clone()]
        );
        assert!(scheme.activate(&[], &[]).is_none());
        assert!(
            scheme
                .activate(rows, &[pure.clone(), pure.clone(), pure.clone()])
                .is_none()
        );
    }
}

#[test]
fn computed_let_and_alias_capture_one_monomorphic_callback() {
    let src = "my apply f x = f x
our indirect f x = {
    my p = apply f
    my alias = p
    alias (p x)
}
our delayed f x = {
    my y=f x
    f y
}";
    check(src, &[("indirect", TWICE), ("delayed", TWICE)]);
    let out = compile(&format!(
        "{src}\nindirect (\\n -> n+1) 40\ndelayed (\\b -> b) true"
    ));
    assert_eq!(out.run(&mut Vec::new(), 64).unwrap(), ["42", "true"]);
}

#[test]
fn substitution_precedes_capture_and_resumption_keeps_the_action_row() {
    let src = "act ask:
    our get: () -> int
    our put: int -> ()
    our stop(x: [ask] _) = catch x:
        get(), k -> 42
        v -> v
act log:
    our mark: int -> int
my handle(a: [ask] _) = catch a:
    ask::get(), k -> 42
    v -> v
my apply f x=f x
my fetch x=ask::get()
our local x = catch ask::get(): ask::get(), k -> 7
our more x = catch ask::get(): ask::get(), k -> k 7
our arm x = catch ask::get(): ask::get(), k -> log::mark 1
our other x = catch ask::put x: ask::get(), k -> ()
our shield f x = handle (f x)
our through x = handle (apply fetch x)
our select x = (apply fetch x).stop
our hidden x = shield fetch x";
    check(
        src,
        &[
            ("local", "any -> int"),
            ("more", "any -> [ask] int"),
            ("arm", "any -> [log] int"),
            ("other", "int -> [ask] ()"),
            ("shield", "('a -> ['e] 'b) -> 'a -> ['e?] ('b | int)"),
            ("through", "any -> int"),
            ("select", "any -> int"),
            ("hidden", "any -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&format!("{src}\nselect 1\nthrough 1\nlocal 1"))
            .run(&mut Vec::new(), 64)
            .unwrap(),
        ["42", "42", "7"]
    );
    let e = Prelude::standard()
        .unwrap()
        .compile_script(format!("{src}\nhidden 1").into())
        .err()
        .unwrap();
    assert!(matches!(e.cause, Cause::Unhandled(_)));
}

#[test]
fn method_body_adds_an_edge_before_the_component_generalizes() {
    let declarations = "act p:
    our get: () -> int
    our stop(x: [p] _) = catch x:
        get(), k -> helper 0
        v -> v
act q:
    our echo: int -> int
";
    let a = "our outer x = (p::get()).stop";
    let b = "our helper x = if true: q::echo x else: outer x";
    let first = ("outer", "any -> [q] int");
    let second = ("helper", "int -> [q] int");
    check(&format!("{declarations}{a}\n{b}"), &[first, second]);
    check(&format!("{declarations}{b}\n{a}"), &[second, first]);
    // Neither an assumed target nor an unannotated callback justifies a dot.
    let src = format!("{declarations}our outer f = (f 1).stop\nour helper x = p::get()");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types[0].1, None);
}

#[test]
fn weak_local_shares_one_callback_row_but_a_new_instance_is_independent() {
    let src = "act a:
    our read: int -> int
act b:
    our read: int -> int
my apply f x = f x
my id x = x
my read_a x = a::read x
my read_b x = b::read x
our shared x = {
    my call = id apply
    my alias = call
    my pending = call read_a
    alias read_b x
}
our fresh x = {
    my pending = apply read_a
    apply read_b x
}";
    check(
        src,
        &[("shared", "int -> [a, b] int"), ("fresh", "int -> [b] int")],
    );
}
