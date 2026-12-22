#![cfg(feature = "syntax")]
//! §5.1a–b. Directed payload and answer constraints at actual delimiters.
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

fn conflict(src: &str) {
    assert_eq!(
        compile(src).err().unwrap().cause,
        Cause::Branch(Error::Inconsistent),
        "{src}"
    );
}

#[test]
fn each_shallow_resume_reaches_the_outer_operation() {
    let src = include_str!("../../../examples/playground/interval-choice.yu");
    assert_eq!(run(src).1, "[20, 30]\n");
    let src = src.replace("outer:branch:work 2", "branch:work 2");
    assert!(matches!(
        compile(&src).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn an_arm_must_accept_all_visible_payloads_in_either_order() {
    let src = r#"act flow 'a:
    our write: 'a -> ()
my h(a:[_] _) = catch a:
    flow::write x,k -> {say x; h(k())}
h {flow::write 1; flow::write "a"; 42}"#;
    assert_eq!(run(src).1, "1\na\n");
    conflict(&src.replace("say x", "say (x + 1)"));
    let reverse = src.replace("1; flow::write \"a\"", "\"a\"; flow::write 1");
    assert_eq!(run(&reverse).1, "a\n1\n");
    conflict(&reverse.replace("say x", "say (x + 1)"));
}

#[test]
fn every_resume_must_satisfy_every_continuation() {
    let src = r#"act ask 'a:
    our get: () -> 'a
my h(a:[ask _] _) = catch a:
    ask::get(), k -> h(k 1)
h {my x:int=ask::get(); my y:str=ask::get(); x}"#;
    conflict(src);
    conflict(&src.replace("k 1", "k \"x\""));
    assert_eq!(run(&src.replace("y:str", "y:int")).0, ["1"]);
    let wide = src.replace("y:str", "y:float").replace("; x}", "; y}");
    assert_eq!(run(&wide).0, ["1.0"]);
}

#[test]
fn parameters_of_one_operation_have_distinct_instantiation_bounds() {
    let src = r#"act transform 'a 'b:
    our run: 'a -> 'b
my h(a:[transform _ _] _) = catch a:
    transform::run x,k -> {say x; h(k 1)}
h {my x:int=transform::run "ok"; my y:int=transform::run true; x+y}"#;
    let (roots, writes) = run(src);
    assert_eq!(roots, ["2"]);
    assert_eq!(writes, "ok\ntrue\n");
    conflict(&src.replace("-> 'b", "-> 'a"));
    for invalid in [
        src.replace(" 'a 'b:", " 'a 'a:"),
        src.replace("-> 'b", "-> 'local"),
        src.replace("[transform _ _]", "[transform _]"),
        src.replace("[transform _ _]", "[transform _ _ _]"),
    ] {
        assert!(compile(&invalid).is_err(), "{invalid}");
    }
}

#[test]
fn cross_operation_bounds_come_from_sharing_state() {
    let state = r#"act state 'a:
    our put: 'a -> ()
    our get: () -> 'a
my $s=0
my h(a:[state _] _) = catch a:
    state::put x,k -> {&s=x; h(k())}
    state::get(),k -> h(k $s)
h {state::put 42; state::get()}"#;
    assert_eq!(run(state).0, ["42"]);
    assert!(compile(&state.replace("put 42", "put \"x\"")).is_err());
    conflict(&state.replace("state::get()}", "my q:str=state::get(); q}"));
    let independent = r#"act state 'a:
    our put: 'a -> ()
    our get: () -> 'a
my h(a:[state _] _) = catch a:
    state::put x,k -> {say x; h(k())}
    state::get(),k -> h(k 9)
h {state::put "ok"; my v:int=state::get(); v}"#;
    assert_eq!(run(independent).0, ["9"]);
}

#[test]
fn a_protected_request_contributes_no_local_bound() {
    let src = r#"act flow 'a:
    our echo: 'a -> 'a
my inner (a:[flow _] _) = catch a: flow::echo x,k -> k (x+1)
my outer (a:[flow _] _) = catch a: flow::echo x,k -> k ("outer"+x)
my call f = inner (f 0)
outer (call (\_ -> flow::echo "ok"))"#;
    assert_eq!(run(src).0, ["outerok"]);
    let grant = src.replace("call f", "call (f: int -> [flow _] str)");
    conflict(&grant);
    assert_eq!(run(&grant.replace("x+1", "\"inner\"+x")).0, ["\"innerok\""]);
}

#[test]
fn an_escaped_continuation_constrains_later_answers() {
    let src = r#"act flow 'a:
    our echo: 'a -> 'a
my postpone(a:[flow _] _) = catch a:
    flow::echo x,k -> (\y -> k (x+y))
    x -> (\_ -> x)
my finish=postpone(flow::echo 20)
finish 1
finish 2"#;
    assert_eq!(run(src).0, ["21", "22"]);
    conflict(&src.replace("finish 2", "finish \"oops\""));
}

#[test]
fn a_resumed_result_can_widen_the_literal_head() {
    let source = r#"act box 'a:
    our pass: 'a -> 'a
my h(a:[box _] list int) = catch a:
    box::pass xs,k -> k(xs + [2])
my once n = box::pass [n]
h(once 1)"#;
    assert_eq!(run(source).0, ["[1, 2]"]);
    assert!(compile(&source.replace("list int", "array int")).is_err());
}

#[test]
fn list_layout_and_invariance_reach_the_original_builder() {
    let src = include_str!("../../../examples/playground/list-ports.yu")
        .replace("act batch:", "act batch 'a:")
        .replace("list int -> list int", "'a -> 'a")
        .replace("[batch]", "[batch _]");
    assert_eq!(run(&src).1, "[7, 1, 9, 7, 2, 9]\n");
    let fixed = r#"act echo 'a:
    our say_it: 'a -> 'a
my h(a:[echo _] _) = catch a:
    echo::say_it x,k -> k x
my xs:list int = [1]
my ys:list float = h(echo::say_it xs)
ys"#;
    assert_eq!(
        compile(fixed).err().unwrap().cause,
        Cause::InconsistentTypes
    );
    assert_eq!(run(&fixed.replace("say_it xs", "say_it [1]")).0, ["[1.0]"]);
}

#[test]
fn recursive_calls_pass_actual_request_bounds_to_the_handler() {
    let src = r#"act stream 'a:
    our next: 'a -> 'a
my h(a:[stream _] _) = catch a:
    stream::next x,k -> h(k (x+1))
my walk n = if n==0: 0 else: (stream::next n) + walk (n-1)
h (walk 4)"#;
    assert_eq!(run(src).0, ["14"]);
    let later = src.replace("(stream::next n) + walk (n-1)", "stream::next (walk (n-1))");
    assert_eq!(run(&later).0, ["4"]);
    conflict(&later.replace("n==0: 0", "n==0: \"bad\""));
}

#[test]
fn packed_calls_still_constrain_each_original_reply_port() {
    let src = r#"act ask 'a:
    our get: () -> 'a
my h(a:[ask _] _) = catch a:
    ask::get(), k -> h(k 2)
my work(x:'b):int = {my n:int=ask::get(); my s:str=ask::get(); n}
my twice(x:'a):int = work x + work x
h (twice 1)"#;
    conflict(src);
    conflict(&src.replace("k 2", "k \"s\""));
    assert_eq!(run(&src.replace("s:str", "s:int")).0, ["4"]);
}
