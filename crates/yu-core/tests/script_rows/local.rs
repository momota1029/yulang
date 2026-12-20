//! §5.1. Callers instantiate a local type independently. A handler
//! must type-check for every choice, before it sees a single call.
use super::*;

const ECHO: &str = "act relay:
    our echo: 'x -> 'x
";
const H: &str = "our h(a:[relay] _) = catch a: relay::echo x,k -> ";
const HANDLED: &str = "'a [relay, 'r] -> ['r] 'a";

fn reject(source: &str) {
    let prelude = Prelude::standard().unwrap();
    for error in [
        prelude.inspect_script(source.into()).err(),
        prelude.compile_script(source.into()).err(),
    ] {
        assert_eq!(
            error.unwrap_or_else(|| panic!("{source}")).cause,
            Cause::InconsistentTypes,
            "{source}"
        );
    }
}

#[test]
fn two_sends_keep_their_own_instance_across_four_resumptions() {
    let source = r#"act relay:
    our echo: 'a -> 'a
our branch(a:[relay] list int) = catch a: relay::echo x,k -> branch (k x) + branch (k x)
our send x = relay::echo x
our work n = {my a:int=send n; my b:str=send "ok"; if b=="ok": [a] else: [0]}
our run n=branch(work n)
run 7"#;
    let schemes = [
        ("branch", "list int [relay, 'r] -> ['r] list int"),
        ("send", "'a -> [relay] 'a"),
        ("work", "int -> [relay] array int"),
        ("run", "int -> list int"),
    ];
    check(source.strip_suffix("\nrun 7").unwrap(), &schemes);
    check(source, &schemes);
    assert_eq!(
        compile(source).run(&mut Vec::new(), 256).unwrap(),
        ["[7, 7, 7, 7]"]
    );
}

#[test]
fn the_arm_and_the_shallow_suffix_have_separate_rows() {
    for (body, handler, use_type) in [
        ("k x", "'a ['r[relay]] -> ['r] 'a", "'a -> [relay] 'a"),
        ("h(k x)", HANDLED, "'a -> 'a"),
        ("{my v=(x,x); my (q,_)=v; h(k q)}", HANDLED, "'a -> 'a"),
        (
            "{my y=relay::echo x; h(k y)}",
            "'a [relay, 'r] -> ['r, relay] 'a",
            "'a -> [relay] 'a",
        ),
    ] {
        let src = format!("{ECHO}{H}{body}\nour run y=h(relay::echo y)");
        check(&src, &[("h", handler), ("run", use_type)]);
    }
}

#[test]
fn a_caller_chosen_answer_with_no_producer_cannot_resume() {
    for (signature, input, pattern, ty, bad) in [
        ("'a -> 'b", "x", "x", "any -> [relay] never", "k x"),
        ("() -> 'a", "()", "()", "() -> [relay] never", "k 1"),
    ] {
        let head = format!(
            "act relay:\n    our stop: {signature}\nour send {input}=relay::stop {input}\nour h(a:[relay] _)=catch a: relay::stop {pattern},k -> "
        );
        check(
            &format!("{head}42"),
            &[("send", ty), ("h", "'a [relay, 'r] -> ['r] ('a | int)")],
        );
        reject(&format!("{head}{bad}"));
    }
    check(
        "act relay:
    our log: 'a -> ()
our send x=relay::log x
our h(a:[relay] _)=catch a: relay::log x,k -> h(k ())",
        &[("send", "any -> [relay] ()"), ("h", HANDLED)],
    );
}

#[test]
fn unit_patterns_check_the_declared_input_in_both_call_forms() {
    for call in ["stop()", "stop ()"] {
        let src = format!(
            "act relay:\n    our stop: () -> 'a\nour h(a:[relay] _)=catch a: relay::{call},k -> 42\nh(relay::stop())"
        );
        check(&src, &[("h", "'a [relay, 'r] -> ['r] ('a | int)")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["42"]);
    }
    reject(&format!(
        "{ECHO}our h(a:[relay] _)=catch a: relay::echo (),k -> 42"
    ));
}

#[test]
fn rigid_types_cannot_be_guessed_observed_or_exported() {
    for arm in [
        "x",
        "h(k 1)",
        "h(k [x])",
        "h(k (x+1))",
        "h(k (x 1))",
        "h(k x.foo)",
        "h(k (x[0]))",
        "h(k (if x==x: x else: x))",
        "h(k (if true: x else: 1))",
        "h(k (relay::echo 1))",
        "{my v=(x,1); my (_,q)=v; h(k q)}",
        "{my v:list int=x; h(k x)}",
        "{my y:int=x; h(k x)}",
    ] {
        reject(&format!("{ECHO}{H}{arm}"));
    }
    reject(&format!(
        "{ECHO}our h z (a:[relay] _) = catch a: relay::echo x,k -> k z"
    ));
    reject(&format!(
        "{ECHO}our h(a:[relay] _) = catch a:
    relay::echo x,k -> \\_ -> k x
    v -> (\\_ -> v)"
    ));
}

#[test]
fn a_fresh_instance_can_pass_the_payload_but_a_shared_weak_one_cannot() {
    let body = format!("{ECHO}{H}h(k (ident x))");
    check(&format!("my ident y=y\n{body}"), &[("h", HANDLED)]);
    reject(&format!("my id0 y=y\nmy ident=id0 id0\n{body}"));
}

#[test]
fn two_arms_for_the_same_operation_open_different_types() {
    let nested = format!(
        "{ECHO}{H}catch (relay::echo 2):
        relay::echo y,j -> j "
    );
    check(
        &format!("{nested}y"),
        &[("h", "'a [relay, 'r] -> ['r, relay] ('a | int)")],
    );
    reject(&format!("{nested}x"));
}
