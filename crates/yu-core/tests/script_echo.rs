#![cfg(feature = "syntax")]
//! §5.1. Each operation-local type is chosen by the caller and
//! remains abstract in the handler, including during a second resume.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};
use yu_core::recursive::branch::Error;

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut stdout = Vec::new();
    let roots = code.run(&mut stdout, 32).unwrap();
    (roots, String::from_utf8(stdout).unwrap())
}

fn reject(src: &str) {
    assert_eq!(
        compile(src).err().unwrap().cause,
        Cause::InconsistentTypes,
        "{src}"
    );
}

const LOCAL: &str = r#"act relay:
    our echo: 'a -> 'a
my h(a:[relay] _) = catch a:
    relay::echo x,k -> h(k x)
h {my x:int=relay::echo 42; my y:str=relay::echo "ok"; say y; x}"#;

#[test]
fn local_parameter_does_not_join_callers() {
    let (roots, trace) = run(LOCAL);
    assert_eq!(roots, ["42"]);
    assert_eq!(trace, "ok\n");
    let parent = LOCAL
        .replace("act relay:", "act relay 'a:")
        .replace("[relay]", "[relay _]");
    assert_eq!(
        compile(&parent).err().unwrap().cause,
        Cause::Branch(Error::Inconsistent)
    );
    let mixed = r#"act relay:
    our echo: 'a -> 'a
my h(a:[relay] _) = catch a:
    relay::echo x,k -> h(k x)
h {my xs:list int=relay::echo [1,2]; my x:int=relay::echo 42; my y:str=relay::echo "ok"; say y; xs+[x]}"#;
    assert_eq!(run(mixed).0, ["[1, 2, 42]"]);
    let pair = mixed.replace(
        "my xs:list int=relay::echo [1,2]",
        "my (xs,_)=relay::echo ([1,2], true)",
    );
    assert_eq!(run(&pair).0, ["[1, 2, 42]"]);
}

#[test]
fn nested_multi_shot_reinstalls_the_same_arm_at_two_types() {
    let src = include_str!("../../../examples/playground/local-echo.yu");
    assert_eq!(run(src).1, "ok\nok\nok\nok\n[42, 42, 42, 42]\n");
}

#[test]
fn payload_is_evaluated_before_dispatch_and_survives_both_resumes() {
    let src = r#"act relay:
    our echo: 'x -> 'x
my $v = 1
my branch(a:[relay] _) = catch a:
    relay::echo x,k -> {&v=2; my y=x; k y + k x}
my work n =
    say 100
    my y=relay::echo $v
    say y
    &v=$v+1
    [y,$v]
branch (work 0)
$v"#;
    let (roots, trace) = run(src);
    assert_eq!(roots, ["[1, 3, 1, 4]", "4"]);
    assert_eq!(trace, "100\n1\n1\n");
}

#[test]
fn arm_cannot_guess_inspect_or_export_a_local_type() {
    for body in ["h(k 42)", "x", "h(k (x+1))", "{my y:int=x; h(k x)}"] {
        reject(&LOCAL.replace("h(k x)", body));
    }
    let escape = r#"act relay:
    our echo: 'x -> 'x
my h(a:[relay] _) = catch a:
    relay::echo x,k -> (\_ -> k x)
    v -> (\_ -> v)
my next=h (relay::echo 42)
next()"#;
    reject(escape);
    reject(&escape.replace("(\\_ -> k x)", "k"));
}

#[test]
fn scopes_do_not_coincide_even_with_identical_declarations() {
    let nested = r#"act relay:
    our echo: 'x -> 'x
my h(a:[relay] _) = catch a:
    relay::echo x,k -> catch (relay::echo 2):
        relay::echo y,j -> j x
h(relay::echo 4)"#;
    reject(nested);
    assert_eq!(run(&nested.replace("j x", "j y")).0, ["2"]);
    reject(&LOCAL.replace("'a -> 'a", "'a -> 'b"));
}

#[test]
fn abstract_type_cannot_reach_an_outer_weak_position() {
    let outer = LOCAL
        .replace(
            "my h",
            r#"my id2=(\f -> f) (\x -> x)
my h"#,
        )
        .replace("h(k x)", "h(k (id2 x))");
    reject(&outer);
    reject(&outer.replace("h(k (id2 x))", "{my (y,_)=id2 (x,1); h(k y)}"));
    let strong = LOCAL
        .replace("my h", "my id2 x=x\nmy h")
        .replace("h(k x)", "h(k (id2 x))");
    assert_eq!(run(&strong).0, ["42"]);
    let inner = LOCAL.replace("h(k x)", r#"{my id2=(\f -> f) (\x -> x); h(k (id2 x))}"#);
    assert_eq!(run(&inner).0, ["42"]);
}

#[test]
fn one_sided_local_variables_do_not_authorize_a_reply() {
    let sink = r#"act relay:
    our log: 'x -> ()
my h(a:[relay] _) = catch a:
    relay::log x,k -> {say 3; h(k())}
h {relay::log 4; relay::log "s"; 5}"#;
    assert_eq!(run(sink).1, "3\n3\n");
    let stop = r#"act relay:
    our escape: () -> 'x
my h(a:[relay] _) = catch a:
    relay::escape(),k -> 42
h (relay::escape())"#;
    assert_eq!(run(stop).0, ["42"]);
    reject(&stop.replace("k -> 42", "k -> k 42"));
}
