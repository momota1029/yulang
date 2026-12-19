#![cfg(feature = "syntax")]
//! §5.2–5.5. Exercise the ordinary CLI image, including stores and I/O.
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, Prelude,
    script::{RunError, Script},
};

const ASK: &str = "act ask:\n    our get: () -> int\n";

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
fn ask(src: &str) -> Vec<String> {
    run(&format!("{ASK}{src}")).0
}
fn unhandled(src: &str) {
    let error = compile(&format!("{ASK}{src}")).err().unwrap();
    assert!(
        matches!(error.cause, Cause::Unhandled(_)),
        "{src}: {error:?}"
    );
}

#[test]
fn playground_examples_use_the_script_entry() {
    let repeated = include_str!("../../../web/playground/examples/repeated-choice.yu");
    assert_eq!(run(&format!("{repeated}\nmain")).0, ["23"]);
    let console = include_str!("../../../web/playground/examples/yulang2-effects.yu");
    assert_eq!(run(console).1, "42\n");
}

#[test]
fn two_resumes_shadow_a_name_without_rebinding_the_captured_partial() {
    let src = r"act ask:
    our get: () -> int
my both(thunk: [ask] int) = catch thunk:
    ask::get(), k -> {
        my first = k 3
        my second = k 7
        first * 1000 + second
    }
my outer x =
    my add = \a b -> x + a + b
    my plus = add 2
    my result = both {
        my branch = ask::get()
        my x = branch * 10
        say x
        plus x
    }
    (result, x, plus 0)
outer 1";
    let (roots, output) = run(src);
    assert_eq!(output, "30\n70\n");
    assert_eq!(roots, ["(33073, 1, 3)"]);
}

#[test]
fn a_lambda_checks_the_written_permission_for_a_direct_computation_input() {
    // Both families have a get operation; the declaration identity matters.
    let prefix = format!("{ASK}act report:\n    our get: () -> int\n");
    for tail in ["7", "hidden 3"] {
        for target in ["a", "(a)"] {
            let source = format!(
                "{prefix}my hidden = \\(a: [report] int) -> catch {target}: ask::get(), k -> k 7\n{tail}"
            );
            let error = compile(&source).err().unwrap_or_else(|| panic!("{source}"));
            assert_eq!(error.cause, Cause::InvalidHandler, "{source}");
            assert_eq!(source[error.range].trim(), "ask::get()", "{source}");
        }
    }

    for row in ["ask", "_"] {
        let source = format!(
            "{prefix}my h = \\(a: [{row}] int) -> catch a: ask::get(), k -> k 7\nask::get() | h"
        );
        assert_eq!(run(&source).0, ["7"]);
    }

    let renamed = r#"mod front:
    pub use std::control::nondet::branch as choose
my h = \(a: [nondet] bool) -> catch a: front::choose(), k -> k true
front::choose() | h"#;
    assert_eq!(run(renamed).0, ["true"]);

    let shadowed = format!(
        r#"{prefix}my h = \(a: [report] int) -> {{
    my a = 5
    catch a: ask::get(), k -> k 7
}}
h 3"#
    );
    assert_eq!(run(&shadowed).0, ["5"]);
}

#[test]
fn nested_direct_catch_checks_the_named_functions_written_permission() {
    let prefix = format!("{ASK}act report:\n    our get: () -> int\n");
    for definition in [
        "our h(a: [report] int) = {my pad = 1; catch a: ask::get(), k -> k 7}",
        "our h(a: [report] int) = if true: (catch (a): ask::get(), k -> k 7) else: 4",
        "our h(a: [report] 't): 't = {my pad = 1; catch a: ask::get(), k -> k 7}",
    ] {
        let source = format!("{prefix}{definition}\n7");
        let error = compile(&source).err().unwrap_or_else(|| panic!("{source}"));
        assert_eq!(error.cause, Cause::InvalidHandler, "{source}");
        assert_eq!(source[error.range].trim(), "ask::get()", "{source}");
    }

    let allowed = format!(
        "{prefix}our h(a: [ask] int) = {{my pad = 1; catch a: ask::get(), k -> k 7}}\nask::get() | h"
    );
    assert_eq!(run(&allowed).0, ["7"]);

    let shadowed = format!(
        "{prefix}our h(a: [report] int) = {{my a = 5; catch a: ask::get(), k -> k 7}}\nh 3"
    );
    assert_eq!(run(&shadowed).0, ["5"]);
}

#[test]
fn a_lambda_catch_on_a_callback_call_keeps_its_existing_capture_permission() {
    let source = format!(
        r#"{ASK}my inner = \f -> catch f(): ask::get(), k -> k 1
my exposed = \(f: () -> [ask] int) -> catch f(): ask::get(), k -> k 1
(catch inner (\() -> ask::get()): ask::get(), k -> k 2,
 catch exposed (\() -> ask::get()): ask::get(), k -> k 2)"#
    );
    assert_eq!(run(&source).0, ["(2, 1)"]);
}

#[test]
fn a_plain_resume_returns_the_raw_value_and_consumes_the_delimiter() {
    assert_eq!(
        ask("catch (ask::get() + 1):\n    ask::get(), k -> k 1\n    x -> x + 100"),
        ["2"]
    );
    assert_eq!(
        ask("catch 3:\n    ask::get(), k -> k 1\n    x -> x + 100"),
        ["103"]
    );
    assert_eq!(
        ask(
            "catch (catch (ask::get() + ask::get()): ask::get(), k -> k 10): ask::get(), k -> k 32"
        ),
        ["42"]
    );
    unhandled("catch (ask::get() + ask::get()): ask::get(), k -> k 1");
    assert_eq!(
        ask("my run (x:[ask] _) = catch x: ask::get(), k -> k 42\nask::get() | run"),
        ["42"]
    );
}

#[test]
fn a_nested_delimiter_can_intercept_a_request_after_resumption() {
    let body = "my h (a:[ask] _) = catch a:
    ask::get(), k -> (catch (k 2): ask::get(), j -> j 40)
h (ask::get() + ask::get())";
    assert_eq!(ask(body), ["42"]);
    let src = "my h (a:[ask] _) = catch a: ask::get(), k -> k 1
my r (a:[ask] _) = catch a: ask::get(), k -> k 2";
    unhandled(&format!("{src}\nr (h (ask::get()+ask::get()+ask::get()))"));
    assert_eq!(
        ask(&format!(
            "{src}\nh (r (h (ask::get()+ask::get()+ask::get())))"
        )),
        ["4"]
    );
}

#[test]
fn each_shot_restores_private_registers_and_preserves_external_updates() {
    let source = format!(
        "{ASK}my h (a:[ask] _) = catch a:
    ask::get(), k -> k 10 + k 20
my $x=0
h {{say 1; my $y=100; my n=ask::get(); say n; &x=$x+1; &y=$y+1; n+$x+$y}}
$x"
    );
    let (roots, stdout) = run(&source);
    assert_eq!(roots, ["235", "2"]);
    assert_eq!(stdout, "1\n10\n20\n");
}

#[test]
fn reinstallation_reenters_the_value_arm_and_preserves_non_tail_callers() {
    assert_eq!(
        ask("my h (a:[ask] _) = catch a:
    ask::get(), k -> h (k 1) + h (k 2)
    v -> v*10
h (ask::get()+ask::get())"),
        ["120"]
    );
    // Sum all four two-digit paths (11+12+21+22).
    assert_eq!(
        ask("my h (a:[ask] _) = catch a:
    ask::get(), k -> h (k 1) + h (k 2)
h (ask::get() * 10 + ask::get())"),
        ["66"]
    );
}

#[test]
fn reinstallation_uses_lexical_bindings_even_for_nullfix_names() {
    for (parameter, continuation, action) in [
        ("x", "next", "next 1"),
        ("x", "redo", "redo(1)"),
        ("x", "last", "(last) 1"),
        ("next", "k", "{k 1}"),
    ] {
        let src = format!(
            "{ASK}our h ({parameter}:[ask] _)=catch {parameter}: ask::get(), {continuation} -> h ({action})
h (ask::get() + ask::get())"
        );
        let code = compile(&src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
        assert_eq!(code.schemes()[0].1.to_string(), "'a [ask, 'r] -> ['r] 'a");
        assert_eq!(code.run(&mut Vec::new(), 4).unwrap(), ["2"]);
    }
}

#[test]
fn recursive_installation_without_a_resume_stops_at_the_cycle() {
    for body in ["h 1", "h (ask::get())"] {
        let src = format!(
            "{ASK}my h (x:[ask] _)=catch x: ask::get(), k -> {{say 1; {body}}}
h (ask::get())"
        );
        let err = compile(&src)
            .err()
            .expect("requires recursive handler code");
        assert!(matches!(err.cause, Cause::Unsupported(_)), "{src}: {err:?}");
    }
    assert_eq!(
        ask("my h (x:[ask] _)=catch x: ask::get(), k -> k 3
h (h (ask::get()+ask::get()))"),
        ["6"]
    );
}

#[test]
fn wrapped_resumption_returns_to_the_expression_before_the_value_arm() {
    let src = format!(
        "{ASK}my h (x:[ask] _)=catch x: ask::get(), k -> {{say 1; h (k 1 + 2)}}
h (ask::get())"
    );
    assert_eq!(run(&src), (vec!["3".into()], "1\n".into()));
    for body in [
        "h ((next) 1 + 2)",
        "h(next(1) + 2)",
        "(next 1 + 2) | h",
        "2 + next 1 | h",
    ] {
        let src = format!(
            "{ASK}our h (a:[ask] _) = catch a:
    ask::get(), next -> {body}
    x -> x * 10
h (ask::get() + ask::get())"
        );
        assert_eq!(run(&src).0, ["60"], "{src}");
    }
    // The original value can be a register outside the delimiter.
    assert_eq!(
        ask("my h (a:[ask] _) = catch a: ask::get(), k -> h (k 1 + 2)
my n = 10
h {my x=ask::get();n}
n"),
        ["12", "10"]
    );
}

#[test]
fn every_shot_has_its_own_ordered_arithmetic_and_lexical_payload() {
    let src = format!(
        "{ASK}my h (x:[ask] _)=catch x:
    ask::get(), k -> h (k 1 * 3) + h (k 2 + 4)
    x -> {{say x;x}}
h (ask::get()+ask::get())"
    );
    // The two mixed paths have the same raw result. The order of
    // their captured computations distinguishes 3*3+4 and (3+4)*3.
    assert_eq!(run(&src), (vec!["64".into()], "18\n13\n21\n12\n".into()));
    let payload = "act p:
    our ask: int -> int
our h (a:[p] _) = catch a: p::ask n,k -> h (k 1 * n + 2)
h (p::ask 3 + p::ask 4)";
    assert_eq!(run(payload).0, ["34"]);
}

#[test]
fn consecutive_blocks_keep_their_position_between_payload_captures() {
    let src = "act p:
    our scale: int -> int
    our shift: () -> int
our h (a:[p] _) = catch a:
    p::scale n, k -> h (k 1 * n)
    p::shift(), k -> h (k 1 + 2)
h (p::shift() + p::shift() + p::scale 3 + p::shift() + p::shift() + p::scale 4)";
    // The first two shifts see 6, then scale 3 sees 10, and scale 4 sees 34.
    assert_eq!(run(src).0, ["136"]);
}

#[test]
fn an_interrupted_reply_only_runs_the_delayed_work_when_resumed() {
    for (arm, expected) in [
        ("h (j 7)", "9"),
        ("h (j 7) + h (j 2)", "13"),
        ("h (j 7 * 2)", "18"),
        ("j 7", "9"),
        ("99", "99"),
    ] {
        let src = format!(
            "{ASK}    our extra: () -> int
our h (x:[ask] _)=catch x:
    ask::get(), k -> h (k (ask::extra()) + 2)
    ask::extra(), j -> {arm}
h (ask::get())"
        );
        assert_eq!(run(&src).0, [expected], "{src}");
    }
}

#[test]
fn pending_work_survives_forwarding_and_multiple_outer_shots() {
    let src = format!(
        "{ASK}my h (x:[ask] _)=catch x: ask::get(), k -> h (k 1 + 2)
our work f=h(ask::get() + f())
my read ()=ask::get()
catch work read: ask::get(),j -> j 6 + j 3"
    );
    assert_eq!(run(&src).0, ["15"]);
    assert_eq!(
        run(&src.replace("work f", "work (f: () -> [ask] int)")).0,
        ["6"]
    );
}

#[test]
fn delayed_arithmetic_uses_one_static_body_with_a_runtime_trip_count() {
    let build = |n| {
        compile(&format!(
            "{ASK}my h (x:[ask] _)=catch x: ask::get(), k -> h (k 1 + 2)
h {{my $x=0;for n in 1..{n}: &x=$x+ask::get(); $x}}"
        ))
        .unwrap()
    };
    let code = build(10000);
    assert_eq!(code.control_words(), build(1).control_words());
    assert_eq!(code.run(&mut Vec::new(), 4).unwrap(), ["30000"]);
}

#[test]
fn repeated_tail_reinstallation_uses_one_static_body() {
    let source = |n| {
        format!(
            "{ASK}my h (a:[ask] _) = catch a:
    ask::get(), k -> h (k 1)
h {{my $x=0; for n in 1..{n}: &x=$x+ask::get(); $x}}"
        )
    };
    let code = compile(&source(10000)).unwrap();
    assert_eq!(
        code.control_words(),
        compile(&source(1)).unwrap().control_words()
    );
    assert_eq!(code.run(&mut Vec::new(), 4).unwrap(), ["10000"]);
    unhandled(
        "my h (a:[ask] _) = catch a: ask::get(), k -> k 1
h {my $x=0; for n in 1..3: &x=$x+ask::get(); $x}",
    );
}

#[test]
fn tail_reinstallation_forwards_the_tag_and_captured_environment() {
    for arm in ["h (k 4)", "h(k 4)"] {
        let src = format!(
            "{ASK}my h(a:[ask] _) = catch a: ask::get(), k -> {arm}
my f=h {{
    my $x=0
    for n in 1..10000: &x=$x+ask::get()
    my z = $x
    \\v -> z+v
}}
(f 1,f 2)"
        );
        let code = compile(&src).unwrap();
        assert_eq!(
            code.control_words(),
            compile(&src.replace("10000", "1")).unwrap().control_words()
        );
        assert_eq!(code.run(&mut Vec::new(), 4).unwrap(), ["(40001, 40002)"]);
    }
    assert_eq!(
        ask(
            "my h(n:int,a:[ask] _) = catch a: ask::get(), k -> h(n+1,k n)
h(19,({my x=ask::get(); my y=ask::get(); \\v -> x+y+v}),3)"
        ),
        ["42"]
    );
}

#[test]
fn a_later_terminal_arm_contributes_a_distinct_function() {
    let get = "ask::get(), k -> h(k 4)";
    let stop = "ask::stop(), _ -> (\\x -> x * 10)";
    for (first, second) in [(get, stop), (stop, get)] {
        let src = format!(
            "{ASK}    our stop: () -> int
my h (a:[ask] _) = catch a:
    {first}
    {second}
our run c = h(({{my n=ask::get(); my m=if c: ask::stop() else: 1; \\x -> n + m + x}}), 3)
(run false,run true)"
        );
        assert_eq!(run(&src).0, ["(8, 30)"]);
    }
}

#[test]
fn applying_the_returned_function_inside_the_arm_is_not_a_tail_transfer() {
    // The arm would return an integer where the value branch returns
    // a function. Forwarding the slot would silently discard the 2.
    for call in ["h(k 4, 2)", "h (k 4) 2"] {
        let src = format!(
            "{ASK}my h(a:[ask] _) = catch a: ask::get(), k -> {call}
h(({{my n=ask::get(); \\x -> n+x}}),38)"
        );
        assert!(compile(&src).is_err(), "{src}");
    }
}

#[test]
fn protected_callback_skips_the_same_parent_inside_a_callee() {
    let src = "my h (a:[ask] _) = catch a: ask::get(), k -> k 1
my call f = h (f 1)";
    unhandled(&format!("{src}\ncall (\\_ -> ask::get())"));
    assert_eq!(
        ask(&format!(
            "{src}\nmy outer (a:[ask] _) = catch a: ask::get(), k -> k 42\nouter (call (\\_ -> ask::get()))"
        )),
        ["42"]
    );
}

#[test]
fn forwarding_restores_skipped_handlers_and_uses_the_original_payload() {
    let src = "act a:
    our x: () -> int
act b:
    our y: () -> int
my inner (c:[a] _) = catch c:
    a::x(), k -> k 2
    v -> v + 1000
my outer (c:[b] _) = catch c:
    b::y(), k -> k 40
outer (inner (b::y() + a::x()))";
    assert_eq!(run(src).0, ["42"]);
    let src = "act query:
    our get: bool -> int
my h (a:[query] _) = catch a:
    query::get x, k if x -> k 7
my rest (a:[query] _) = catch a:
    query::get b, k -> if b: k 0 else: k 35
rest (h (query::get false + 7))";
    assert_eq!(run(src).0, ["42"]);
}

#[test]
fn unit_and_never_have_distinct_resumption_rules() {
    let src = r#"act log:
    our tell: str -> ()
my h (a:[log] _) = catch a:
    log::tell x, k -> {say x; k()}
h {log::tell "hi"; 42}"#;
    let (roots, out) = run(src);
    assert_eq!(roots, ["42"]);
    assert_eq!(out, "hi\n");
    let stop = "act e:
    our die: str -> never
my h (a:[e] _) = catch a:
    e::die x, _ -> x
h (e::die \"boom\")";
    assert_eq!(run(stop).0, ["\"boom\""]);
    assert!(compile(&stop.replace("x, _ -> x", "x, k -> k()")).is_err());
}

#[test]
fn permissions_and_port_types_are_checked_before_running() {
    let no_permission = compile(&format!("{ASK}my h x = catch x: ask::get(), k -> k 1\n0"))
        .err()
        .unwrap();
    assert_eq!(no_permission.cause, Cause::InvalidHandler);
    for bad in [
        "catch ask::get(): ask::get(), k -> k true",
        "catch ask::get(1): ask::get(), k -> k 1",
        "my h (a:[ask] bool) = catch a: ask::get(), k -> k 1\nh (ask::get())",
    ] {
        assert!(compile(&format!("{ASK}{bad}")).is_err(), "{bad}");
    }
    assert_eq!(
        ask(
            "my h (a:[_] _) = catch a: ask::get(), k -> k 1\nh (if true: ask::get() else: ask::get())"
        ),
        ["1"]
    );
}

#[test]
fn a_junction_retries_only_the_suffix_of_the_comparison() {
    let prefix = "my h (a:[ask] _) = catch a: ask::get(), k -> k 10 + k 20";
    assert_eq!(
        ask(&format!(
            "{prefix}\nh (if ask::get() == any [10,20]: 1 else: 3)"
        )),
        ["2"]
    );
    unhandled(&format!(
        "{prefix}\nh (if any [10,20] == ask::get(): 1 else: 3)"
    ));
    assert_eq!(
        ask(
            "my h (a:[ask] _) = catch a: ask::get(), k -> h (k 10) + h (k 20)
h (if any [10,20] == ask::get(): 1 else: 3)"
        ),
        ["5"]
    );
}

#[test]
fn discarded_continuations_do_not_execute_and_abort_never_returns_to_the_arm() {
    let src =
        format!("{ASK}my h (a:[ask] _) = catch a: ask::get(), _ -> 20\nh {{ask::get(); say 5; 9}}");
    let (roots, out) = run(&src);
    assert_eq!(roots, ["20"]);
    assert_eq!(out, "");
    let src = format!(
        "{ASK}my h (a:[ask] _) = catch a: ask::get(), k -> k 1 + k 2\nh {{say 7; my n=ask::get(); say n; builtin::abort \"stop\"; n}}"
    );
    let mut out = Vec::new();
    assert!(
        matches!(compile(&src).unwrap().run(&mut out,16),Err(RunError::Abort(t)) if t.as_ref()=="stop")
    );
    assert_eq!(out, b"7\n1\n");
}

#[test]
fn each_parent_is_granted_independently_at_an_annotated_callback() {
    let src = r#"act ask:
    our get: () -> int
act more:
    our get: () -> int
my h (a:[ask, more] _) = catch a:
    ask::get(), k -> h (k 1)
    more::get(), k -> h (k 2)
my outer (a:[ask,more] _) = catch a:
    ask::get(), k -> outer (k 30)
    more::get(), k -> outer (k 40)
my go (f: _ -> [ask] _) = h (f 0)
outer (go (\_ -> ask::get() + more::get()))"#;
    for (row, expected) in [
        ("[ask]", "41"),
        ("[more]", "32"),
        ("[_]", "3"),
        ("[]", "70"),
    ] {
        assert_eq!(
            run(&src.replace("-> [ask]", &format!("-> {row}"))).0,
            [expected]
        );
    }
}

#[test]
fn a_later_glob_cannot_cancel_an_earlier_denial() {
    let src = r#"my h (a:[ask] _) = catch a: ask::get(), k -> k 1
my outer (a:[ask] _) = catch a: ask::get(), k -> k 42
my go (f: int -> [_] int) = h (f 0)
my carry f = go f
my expose (f: int -> [ask] int) = go f
my bridge f = go (\x -> f x)
my q = \_ -> ask::get()
h (q 0)
outer (carry q)
outer (expose q)
outer (bridge q)"#;
    assert_eq!(ask(src), ["1", "42", "1", "42"]);
    for bad in ["bool -> [_] int", "int -> [_] bool"] {
        assert!(compile(&format!("{ASK}{}", src.replace("int -> [_] int", bad))).is_err());
    }
}

#[test]
fn imported_callbacks_in_data_keep_their_original_caller() {
    assert_eq!(
        ask(r#"my h (a:[ask] _) = catch a: ask::get(), k -> k 1
my outer (a:[ask] _) = catch a: ask::get(), k -> k 42
my record rec = h (rec.reader 0)
my tuple (f,g) = h (f g)
my q = \_ -> ask::get()
outer (record {reader:q})
outer (tuple (q,0))"#),
        ["42", "42"]
    );
}

#[test]
fn call_tail_can_supply_unit_to_handlers_and_callback_ports() {
    assert_eq!(
        ask("my h (a:[ask] _) = catch a: ask::get(), k -> k 1
my go (f: () -> [ask] int) = h (f())
my reader()=ask::get()
my empty (a:[ask] ()) = catch a: ask::get(), _ -> ()
go reader
empty()"),
        ["1", "()"]
    );
}

#[test]
fn wrapped_resumes_can_repeat_another_operation_in_the_action_or_arm() {
    let source = "act ask:
    our get: () -> int
act more:
    our get: () -> int
my h (a:[ask] _) = catch a: ask::get(), k -> $$
my outer (a:[more] _) = catch a: more::get(), k -> k 5
outer (h (ask::get() + more::get()))";
    let once = source.replace("$$", "h (k 1)");
    assert_eq!(run(&once).0, ["6"]);
    let between = once.replace("more::get()))", "more::get() + ask::get()))");
    assert_eq!(run(&between).0, ["7"]);
    for arm in [
        "k 1 + k 2",
        "k 1 + h (k 2)",
        "h (k 1) + k 2",
        "h (k 1) + h (k 2)",
    ] {
        let twice = source.replace("$$", arm);
        assert!(
            matches!(compile(&twice).err().unwrap().cause, Cause::Unhandled(_)),
            "{twice}"
        );
        assert_eq!(
            run(&twice.replace("k -> k 5", "k -> outer (k 5)")).0,
            ["13"]
        );
    }
    let recursive = source
        .replace("ask::get() + more::get()", "ask::get() + ask::get()")
        .replace("$$", "h (k (more::get()))");
    assert!(matches!(
        compile(&recursive).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
    assert_eq!(
        run(&recursive.replace("k -> k 5", "k -> outer (k 5)")).0,
        ["10"]
    );
}

#[test]
fn a_reinstalled_handler_starts_before_the_argument_of_the_resumption() {
    let src = format!(
        "{ASK}    our next_value: () -> int
my h (x:[ask] _)=catch x:
    ask::get(), k -> h (k (ask::next_value()))
    ask::next_value(), j -> h (j 2) + h (j 3)
h (ask::get()+ask::get())"
    );
    assert_eq!(run(&src).0, ["20"]);
    let stop = src.replace("h (j 2) + h (j 3)", "9");
    assert_eq!(run(&stop).0, ["9"]);
    let abortive = stop
        .replace("next_value: () -> int", "next_value: () -> never")
        .replace("j -> 9", "_ -> 9");
    assert_eq!(run(&abortive).0, ["9"]);
    let one = src.replace("h (j 2) + h (j 3)", "h (j 7)");
    assert_eq!(run(&one).0, ["14"]);
    let cycle = one.replace("k (ask::next_value())", "k (ask::get())");
    assert!(matches!(
        compile(&cycle).unwrap().run(&mut Vec::new(), 8192),
        Err(RunError::Timeout)
    ));
}

#[test]
fn a_bare_shot_in_the_reply_forwards_the_remainder_of_both_computations() {
    let first = "    ask::get(), k -> h (k (ask::next_value()))";
    let second = "    ask::next_value(), j -> j 7";
    for arms in [format!("{first}\n{second}"), format!("{second}\n{first}")] {
        let src = format!(
            "{ASK}    our next_value: () -> int
my h (x:[ask] _)=catch x:
{arms}
h (ask::get())"
        );
        assert_eq!(run(&src).0, ["7"]);
        for (twice, op) in [
            (
                src.replace("h (ask::get())", "h (ask::get()+ask::get())"),
                "get",
            ),
            (
                src.replace(
                    "k (ask::next_value())",
                    "k (ask::next_value()+ask::next_value())",
                ),
                "next_value",
            ),
        ] {
            assert!(matches!(
                compile(&twice).err().unwrap().cause,
                Cause::Unhandled(_)
            ));
            let outside = twice.replace("\nh (ask::", "\ncatch h (ask::");
            assert_eq!(
                run(&format!("{outside}: ask::{op}(), f -> f 100")).0,
                ["107"]
            );
        }
    }
}

#[test]
fn each_interruption_in_a_chain_passes_the_original_suffix_to_a_nested_catch() {
    let src = format!(
        "{ASK}    our next_value: () -> int
    our again: () -> int
my h (x:[ask] _)=catch x:
    ask::again(), z -> catch z 8: ask::get(), u -> u 3
    ask::get(), k -> h (k (ask::next_value()))
    ask::next_value(), j -> h (j (ask::again()))
h (ask::get()+ask::get())"
    );
    assert_eq!(run(&src).0, ["11"]);
    let third = src.replace("+ask::get()", "+ask::get()+ask::get()");
    assert!(matches!(
        compile(&third).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn another_parent_can_resume_on_either_side_of_the_local_request() {
    for expression in [
        "more::get()+ask::next_value()",
        "ask::next_value()+more::get()",
    ] {
        let src = format!(
            "{ASK}    our next_value: () -> int
act more:
    our get: () -> int
my h (x:[ask] _)=catch x:
    ask::get(), k -> h (k ({expression}))
    ask::next_value(), j -> h (j 7)
catch h (ask::get()): more::get(), t -> t 1 + t 2"
        );
        assert_eq!(run(&src).0, ["17"]);
    }
}

#[test]
fn normal_returns_use_case_coverage_but_partial_operations_still_forward() {
    assert_eq!(
        ask("catch true:
    ask::get(), _ -> 3
    true -> 1
    false -> 2"),
        ["1"]
    );
    assert_eq!(
        ask("catch (ask::get() == 0):
    ask::get(), k -> if k 1: 10 else: 20
    true -> 1
    false -> 2"),
        ["20"]
    );
    assert_eq!(
        ask("catch 4:
    ask::get(), _ -> 3
    ..0 -> 1
    1.. -> 2"),
        ["2"]
    );
    let incomplete = "catch true:
    ask::get(), _ -> 3
    true -> 1
    false if true -> 2";
    assert_eq!(
        compile(&format!("{ASK}{incomplete}")).err().unwrap().cause,
        Cause::NonExhaustiveCase
    );
    let split = "act q:
    our get: bool -> int
catch (q::get true):
    q::get true, k -> k 1
    q::get false, k -> k 2";
    assert!(matches!(
        compile(split).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn local_family_shadows_a_host_only_in_the_importing_module() {
    let src = r#"act out:
    our write: int -> int
say 1
catch out::write 20: out::write n, k -> k (n+2)
say 3"#;
    let (roots, stdout) = run(src);
    assert_eq!(roots, ["()", "22", "()"]);
    assert_eq!(stdout, "1\n3\n");
    let e = compile("act out:\n    our say: str -> ()\nout::write \"wrong\"")
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::Unknown("write".into()));
}

#[test]
fn polymorphic_abort_uses_the_actual_layout_on_both_exits() {
    let sub = "pub act exit 'a:
    pub stop: 'a -> never
    pub run(x: [_] 'a): 'a = catch x:
        stop a, _ -> a
        a -> a";
    for (value, use_v, expected) in [
        ("(1, 2)", "v", "(1, 2)"),
        ("{x:7,}", "v.x", "7"),
        ("just 1", "v", "just 1"),
        (r"\i -> i + 1", "(v 4)", "5"),
        ("()", "v", "()"),
    ] {
        for body in [value.to_string(), format!("exit::stop ({value})")] {
            let src = format!("{sub}\nmy v = exit::run:\n    {body}\nsay {use_v}");
            assert_eq!(run(&src).1, format!("{expected}\n"), "{src}");
        }
    }
    for (flag, expected) in [("true", "(1, 2)\n"), ("false", "(3, 4)\n")] {
        let src = format!("{sub}\nsay: exit::run:\n    if {flag}: exit::stop (1, 2) else: (3, 4)");
        assert_eq!(run(&src).1, expected);
    }
}
