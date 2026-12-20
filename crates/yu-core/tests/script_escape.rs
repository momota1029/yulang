#![cfg(feature = "syntax")]
//! Escaping §5.2–5.5 continuations use the same script VM as their callers.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

const SUSPEND: &str = r#"act ask:
    our get: () -> int
my suspend (a: [ask] _) = catch a:
    ask::get(), k -> k
    v -> \_ -> v
"#;

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}
fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut buf = Vec::new();
    let roots = code
        .run(&mut buf, 16)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    (roots, String::from_utf8(buf).unwrap())
}

const REENTER: &str = r#"act ask:
    our get: () -> int
    our stop: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> {my f=h(k 4); my n=f 7; \x -> n+x}
    ask::stop(), _ -> (\x -> x*10)
our run c = h(({my n=ask::get(); my m=if c: ask::stop() else: 1; \x -> n+m+x}), 3)
(run false,run true)"#;

#[test]
fn a_call_inside_an_arm_can_reach_a_later_closure_or_the_same_arm_again() {
    for call in ["f 7", "f(7)", "7 | f"] {
        let src = REENTER.replace("f 7", call);
        assert_eq!(run(&src).0, ["(15, 73)"]);
        let nested = src.replace("n=ask::get()", "n=ask::get()+ask::get()");
        assert_eq!(run(&nested).0, ["(26, 80)"]);
    }
    let twice = REENTER.replace("f 7", "(f 7)+(f 5)");
    assert_eq!(run(&twice).0, ["(25, 123)"]);
    let bad = REENTER
        .replace("x*10", "if x: 1 else: 2")
        .replace("(run false,run true)", "run false");
    assert_eq!(compile(&bad).err().unwrap().cause, Cause::InconsistentTypes);
}

#[test]
fn recursive_calls_of_a_captured_result_restore_the_callers_argument() {
    let captured = REENTER.replace(r"my n=f 7; \x -> n+x", r"\x -> f x + 1");
    assert_eq!(run(&captured).0, ["(9, 31)"]);
    let twice = captured.replace("f x + 1", "(f x) + (f x)");
    assert_eq!(run(&twice).0, ["(16, 60)"]);
    let nested = captured.replace("n=ask::get()", "n=ask::get()+ask::get()");
    assert_eq!(run(&nested).0, ["(14, 32)"]);
    let live = nested.replace("f x + 1", "f (x+1) + x");
    assert_eq!(run(&live).0, ["(21, 57)"]);
}

#[test]
fn a_request_after_each_captured_call_can_be_resumed_twice() {
    let src = r#"act log:
    our note: () -> int
act ask:
    our get: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> {my f=h(k 4); \x -> f (x+2) + log::note()}
our run ()=h(({my n=ask::get()+ask::get(); \x -> n+x}),3)
my outer (a:[log] _) = catch a: log::note(), k -> outer(k 10)+outer(k 20)
outer (run())"#;
    let script = compile(src).unwrap();
    assert_eq!(script.schemes()[0].1.to_string(), "() -> [log] int");
    // Two choices at each depth. The four branches give 35,45,45,55.
    assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), ["180"]);
}

#[test]
fn captured_calls_support_unit_and_list_arguments() {
    let src = r#"act ask:
    our get: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> {my f=h(k 4); \x -> f x}
our run ()=h(({my n=ask::get()+ask::get(); \x -> [n] + x}),[3])
run()"#;
    assert_eq!(run(src).0, ["[8, 3]"]);
    let unit = src.replace("[n] + x", "n").replace(",[3]", ",()");
    assert_eq!(run(&unit).0, ["8"]);
}

#[test]
fn forwarding_a_weak_alias_does_not_pack_a_recursive_dispatch_target() {
    let src = REENTER.replace(r"my n=f 7; \x -> n+x", "say (f 7); f");
    let (roots, stdout) = run(&src);
    assert_eq!(roots, ["(8, 30)"]);
    assert_eq!(stdout, "12\n70\n");
    let condition = src.replace("say (f 7); f", "if f 2 == 20: f else: h(k 6)");
    assert_eq!(run(&condition).0, ["(10, 30)"]);
}

#[test]
fn calls_in_the_late_block_send_to_the_enclosing_handler() {
    let src = format!("act log:\n    our note: () -> int\n{}", REENTER
        .replace("x*10", "log::note()+x*10")
        .replace("(run false,run true)", "my outer(a:[log] _) = catch a: log::note(), k -> outer(k 5)\n(outer (run false), outer (run true))"));
    assert_eq!(run(&src).0, ["(15, 78)"]);
    let unhandled = src.replace("outer (run true)", "run true");
    assert!(matches!(
        compile(&unhandled).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
    let arg = REENTER.replace("f 7", "f {say 1; 7}");
    let (roots, stdout) = run(&arg);
    assert_eq!(roots, ["(15, 73)"]);
    assert_eq!(stdout, "1\n1\n");
}

#[test]
fn prefix_runs_once_suffix_runs_at_each_call_after_return() {
    for arm in ["k", r"\x -> k x"] {
        let handler = SUSPEND.replace("-> k\n", &format!("-> {arm}\n"));
        let (roots, writes) = run(&format!(
            "{handler}my later = suspend {{say 1; my n=ask::get(); say n; n+1}}
say 0
later 10
later 20"
        ));
        assert_eq!(roots, ["()", "11", "21"]);
        assert_eq!(writes, "1\n0\n10\n20\n");
    }
}

#[test]
fn locals_are_private_external_references_remain_shared() {
    let src = "my $shared=0
my f = suspend {my $local=5; my n=ask::get(); &local=$local+n; &shared=$shared+1; ($local * 10)+$shared}
f 1
f 2
$shared";
    assert_eq!(run(&format!("{SUSPEND}{src}")).0, ["61", "72", "2"]);
}

#[test]
fn returned_functions_capture_values_lists_and_partial_applications() {
    let src = SUSPEND.replace("-> k\n", "-> offset k\n");
    let src = src.replace(
        "my suspend",
        "my offset (f: int -> [ask] int) x = f (x + 1)\nmy suspend",
    );
    assert_eq!(
        run(&format!("{src}my f = suspend (ask::get()+39)\nf 2")).0,
        ["42"]
    );
    let src = "my f = suspend [ask::get(), 7]\nmy g = suspend [42]\nf 1\ng 9\nf 2";
    assert_eq!(
        run(&format!("{SUSPEND}{src}")).0,
        ["[1, 7]", "[42]", "[2, 7]"]
    );
}

#[test]
fn qr_update_replays_the_original_widths_and_values() {
    let src = r#"my later = suspend: {
    my add = qr_update [[3.0,6.0]]
    my x = ask::get()*1.0
    add [[x,2.0*x]]
}
later 4
later 0
"#;
    assert_eq!(
        run(&format!("{SUSPEND}{src}")).0,
        ["[[5.0, 10.0]]", "[[3.0, 6.0]]"]
    );
}

#[test]
fn caller_can_capture_the_remaining_request_and_replay_detached_locals() {
    let src = "my f = suspend {my $v=ask::get(); my b=ask::get(); &v=$v+b; $v}
catch (f 10): ask::get(), k -> k 2 + k 3
my g = suspend (f 10)
g 5
g 6";
    assert_eq!(run(&format!("{SUSPEND}{src}")).0, ["25", "15", "16"]);
}

#[test]
fn jumps_in_a_saved_body_preserve_the_callers_junction_choices() {
    let src = "my f = suspend {my x=ask::get(); if x==1: ask::get() else: 3}
my g = suspend (f 1)
if any [1,2] == g 2: 1 else: 0
if any [1,2] == g 3: 1 else: 0";
    assert_eq!(run(&format!("{SUSPEND}{src}")).0, ["1", "0"]);
}

#[test]
fn protected_and_permitted_resumptions_keep_distinct_visibility() {
    let src = format!(
        "{SUSPEND}my later = suspend (ask::get()+ask::get())
my h (a:[ask] _) = catch a: ask::get(), k -> k 1
my outer (a:[ask] _) = catch a: ask::get(), k -> k 42
my call f = h (f 10)"
    );
    let permitted = src.replace("call f", "call (f: int -> [ask] int)");
    assert_eq!(run(&format!("{src}\nouter (call later)")).0, ["52"]);
    assert_eq!(run(&format!("{permitted}\nouter (call later)")).0, ["11"]);
    for expr in ["call later", "later 1"] {
        let e = compile(&format!("{src}\n{expr}")).err().unwrap();
        assert!(matches!(e.cause, Cause::Unhandled(_)), "{e:?}");
    }
}

#[test]
fn the_reply_and_all_possible_targets_are_checked_before_execution() {
    let src = format!("{SUSPEND}my f=suspend (ask::get()+1)\nf true");
    assert!(matches!(
        compile(&src).err().unwrap().cause,
        Cause::Branch(_)
    ));
    let bad = SUSPEND.replace(r"\_ -> v", r"\x -> if x: 1 else: 2");
    let src = format!("{bad}my f=suspend (ask::get()+1)\nf 1");
    assert!(compile(&src).is_err());
}

#[test]
fn a_saved_symbol_can_be_opened_twice_and_return_another_suspension() {
    let src = include_str!("../../../examples/playground/step-search.yu");
    assert_eq!(run(src).1, "[11, 12]\n[21, 22]\n");
}

#[test]
fn a_shared_symbol_uses_the_environment_of_the_returning_site() {
    let src = r#"act search:
    our pick: () -> bool
    our reject: () -> never
my step(action: [search] _) = catch action:
    search::reject(), _ -> :none
    search::pick(), k -> :more k
    x -> :done x
my empty () = search::reject()
my split(action: [search] _) = catch action:
    search::reject(), _ -> :none
    search::pick(), k -> :some (k true, \() -> k false)
    x -> :some (x, empty)
my first = split {say 1; my n=search::pick(); say n; if n: 40 else: 2}
say 0
case first:
    :none -> 0
    :some (x, rest) -> x + (case step(rest()): :done y -> y, :more k -> 0, :none -> 0)
"#;
    let (roots, writes) = run(src);
    assert_eq!(roots, ["()", "42"]);
    assert_eq!(writes, "1\ntrue\n0\nfalse\n");
    let action = "{say 1; my n=search::pick(); say n; if n: 40 else: 2}";
    assert_eq!(run(&src.replace(action, "8")).0, ["()", "8"]);
    assert_eq!(
        run(&src.replace(action, "(search::reject())")).0,
        ["()", "0"]
    );
    let missing = src.replace("    :none -> 0\n", "");
    assert!(matches!(
        compile(&missing).err().unwrap().cause,
        Cause::InconsistentTypes
    ));
}

#[test]
fn a_suspended_callback_inside_a_symbol_is_still_protected() {
    let src = r#"act ask:
    our get: () -> int
my suspend (a: [ask] _) = catch a:
    ask::get(), k -> :wait k
    v -> :done v
my later = suspend (ask::get()+ask::get())
my h (a:[ask] _) = catch a: ask::get(), k -> k 1
my outer (a:[ask] _) = catch a: ask::get(), k -> k 42
my call data = case data:
    :wait k -> h (k 10)
    :done x -> x
outer (call later)"#;
    assert_eq!(run(src).0, ["52"]);
    let forwarded = src.replace("case data:", "case (catch data: x -> x):");
    assert_eq!(run(&forwarded).0, ["52"]);
    let unhandled = src.replace("outer (call later)", "call later");
    assert!(matches!(
        compile(&unhandled).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}
