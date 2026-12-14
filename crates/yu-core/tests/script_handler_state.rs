#![cfg(feature = "syntax")]
//! §4.2, §5.2–5.5. Calls across reinstallations of a shallow handler.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut buf = Vec::new();
    let roots = code
        .run(&mut buf, 8)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    (roots, String::from_utf8(buf).unwrap())
}

#[test]
fn listen_reinstalls_with_the_log_and_returns_the_action_result() {
    let (roots, stdout) = run(include_str!("../../../examples/10_effect_handler.yu"));
    assert_eq!(roots, [r#"(9, "3\n6\n")"#]);
    assert_eq!(stdout, "");
}

const ASK: &str = "act ask:\n    our get: () -> int\n";

#[test]
fn reinstall_copies_callback_closures_simultaneously_and_per_shot() {
    let src = format!(
        "{ASK}my inc x=x+1
my double x=x*2
our h(f,g,w,x:[ask] _)=catch x:
    ask::get(), k -> h(g,w,f,k (f 5))
h(inc,double,(\\x -> x*3),ask::get()*10000+ask::get()*100+ask::get())"
    );
    assert_eq!(run(&src).0, ["61015"]);
    let shots = "act ask:
    our get: () -> int
my inc x=x+1
my double x=x*2
our h(f,g,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f 5)) + h(f,g,k (g 5))
h(inc,double,ask::get()*100+ask::get())";
    assert_eq!(run(shots).0, ["3232"]);
    let captured = r"act ask:
    our get: () -> int
my h(f,g,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f 5))
our run a b=h((\x -> x+a),(\x -> x+b),ask::get()*100+ask::get())
(run 1 2, run 3 4)";
    assert_eq!(run(captured).0, ["(607, 809)"]);
}

#[test]
fn unrelated_closures_do_not_flow_into_swapped_parameters() {
    let src = "act ask:
    our get: () -> int
act unrelated:
    our get: () -> int
my ignored x=unrelated::get()
my inc x=x+1
my double x=x*2
our h(f,g,unused,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,unused,k (f 5))
h(inc,double,ignored,ask::get()*100+ask::get())";
    assert_eq!(run(src).0, ["610"]);
}

#[test]
fn a_selected_callback_can_interrupt_its_own_reply() {
    let src = r"act ask:
    our get: () -> int
    our next_value: () -> int
my make c n=if c: (\_ -> ask::next_value()+n) else: (\_ -> n)
our h(f: () -> [ask] int, x:[ask] _)=catch x:
    ask::get(), k -> h(f, k (f ()))
    ask::next_value(), j -> h(f,j 2) + h(f,j 3)
our g c n=h(make c n,ask::get()+ask::get())
(g true 2,g false 3)";
    assert_eq!(run(src).0, ["(36, 6)"]);
    let cycle = "act ask:
    our get: () -> int
    our next_value: () -> int
my ask_more ()=ask::get()
our h(f: () -> [ask] int, x:[ask] _)=catch x:
    ask::get(), k -> h(f, k (f ()))
    ask::next_value(), j -> h(f, j 7)
our g ()=h(ask_more,ask::get())
catch g (): ask::next_value(), j -> j 42";
    assert!(matches!(
        compile(cycle).unwrap().run(&mut Vec::new(), 8192),
        Err(yu_core::effect::nominal::syntax::script::RunError::Timeout)
    ));
}

#[test]
fn state_arguments_can_swap_and_precede_the_computation() {
    let src = format!(
        "{ASK}my h(a: int, body: [ask] _, b: int) = catch body:
    ask::get(), k -> h(b, k a, a)
    x -> x*100+a*10+b
h(2, ask::get()*10 + ask::get(), 3)
h 4 (ask::get()) 5"
    );
    assert_eq!(run(&src).0, ["2323", "454"]);
}

#[test]
fn an_interrupted_reply_reads_the_old_state_and_reinstalls_the_new_one_per_shot() {
    let src = format!(
        "{ASK}    our next_value: () -> int
my h(x:[ask] _,n:int)=catch x:
    ask::get(), k -> h(k (ask::next_value()+n), n+1)
    ask::next_value(), j -> h(j n,n+1) + h(j (n+1),n+2)
    v -> v*10+n
h(ask::get(),2)"
    );
    // The two reply values are 3+2 and 4+2. The final states are 4 and 5.
    assert_eq!(run(&src).0, ["119"]);
    assert_eq!(
        run(&src.replace("h(j n,n+1) + h(j (n+1),n+2)", "j n")).0,
        ["5"]
    );
}

#[test]
fn two_shots_restore_the_caller_before_the_next_use_and_after_return() {
    let src = format!(
        "{ASK}my h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> h(k 1, n*10+1) + h(k 2, n*10+2) + n
    v -> n
h(ask::get() + ask::get(), 0)"
    );
    // Leaves 11,12,21,22. Each branch then adds its own incoming prefix.
    assert_eq!(run(&src).0, ["69"]);
}

#[test]
fn a_bare_resume_still_skips_the_value_arm_and_forwards_a_second_request() {
    let src = format!(
        "{ASK}my h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> k n
    v -> 99
catch h(ask::get() + ask::get(), 20):
    ask::get(), j -> j 22"
    );
    assert_eq!(run(&src).0, ["42"]);
}

#[test]
fn missing_state_and_invalid_initial_or_recursive_arguments_are_rejected() {
    let src = format!(
        "{ASK}my h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> h(k 1, n+1)
    v -> n
h(ask::get(), 0)"
    );
    assert_eq!(
        compile(&src.replace(", 0)", ")")).err().unwrap().cause,
        Cause::Arity
    );
    for bad in [src.replace(", 0)", ", true)"), src.replace("n+1", "false")] {
        assert_eq!(compile(&bad).err().unwrap().cause, Cause::InconsistentTypes);
    }
}

#[test]
fn reassignment_of_a_tuple_does_not_move_or_alias_the_argument_source() {
    let src = format!(
        "{ASK}my h(x: [ask] _, pair: (int, int)) = catch x:
    ask::get(), k -> {{my (a, b) = pair; h(k a, (b, a))}}
    v -> (v, pair)
my p = (2,3)
h(ask::get(),p)
p"
    );
    assert_eq!(run(&src).0, ["(2, (3, 2))", "(2, 3)"]);
}

#[test]
fn repeated_reinstallation_is_one_body_even_with_a_state_parameter() {
    let src = |n| {
        format!(
            "{ASK}my h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> h(k n, n+1)
    v -> n
h({{for i in 1..{n}: ask::get(); ()}}, 0)"
        )
    };
    let s = compile(&src(10000)).unwrap();
    assert_eq!(s.control_words(), compile(&src(1)).unwrap().control_words());
    assert_eq!(s.run(&mut Vec::new(), 4).unwrap(), ["10000"]);
}

#[test]
fn partially_applied_handlers_keep_the_action_and_other_arguments_separate() {
    let src = format!(
        "{ASK}my h(n: int, x: [ask] _) = catch x:
    ask::get(), k -> h(n+1, k n)
my g(x: [ask] _, n: int) = catch x:
    ask::get(), k -> g(k n, n+1)
my start = h {{say 1; 20}}
my action = g {{say 2; ask::get() + ask::get()}}
say 3
ask::get() + ask::get() | start
start (ask::get())
ask::get() | h 8
action 5
9 | action"
    );
    let (roots, stdout) = run(&src);
    assert_eq!(roots, ["()", "41", "20", "8", "11", "19"]);
    assert_eq!(stdout, "1\n3\n2\n2\n");
}

#[test]
fn a_piped_computation_waits_for_the_state_and_runs_under_the_handler_each_time() {
    let src = format!(
        "{ASK}my h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> h(k n, n+1)
my g = {{say 1; ask::get()}} + ask::get() | h
say 2
g 20
6 | g"
    );
    let (roots, stdout) = run(&src);
    assert_eq!(roots, ["()", "41", "13"]);
    assert_eq!(stdout, "2\n1\n1\n");
}

#[test]
fn the_piped_operand_keeps_its_bindings_and_precedence_when_a_parameter_shadows_them() {
    let src = format!(
        "{ASK}my h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> k n
my offset = 2
my start = offset + 10 * ask::get() | h
my apply offset = start offset
apply 4"
    );
    assert_eq!(run(&src).0, ["42"]);
}

#[test]
fn piping_a_resume_to_its_handler_uses_the_same_runtime_edge_as_application() {
    for arm in ["k n | h (n+1)", "(k n) | h (n+1)", "h(n+1, k n)"] {
        let src = format!(
            "{ASK}my h(n: int, x: [ask] _) = catch x:
    ask::get(), k -> {arm}
h(20, ask::get() + ask::get())"
        );
        assert_eq!(run(&src).0, ["41"]);
    }
    let src = format!(
        "{ASK}my g(x: [ask] _, n: int) = catch x:
    ask::get(), k -> {{my f = k n | g; f (n+1)}}
g(ask::get() + ask::get(), 20)"
    );
    assert_eq!(run(&src).0, ["41"]);
}

#[test]
fn a_forwarded_request_restores_the_inner_state_on_every_outer_shot() {
    let src = format!(
        "{ASK}act tick:
    our step: () -> ()
my count(x: [tick] _, i: int) = catch x:
    tick::step(), k -> count(k (), i+1)
    n -> n+i
catch count({{tick::step(); my a = ask::get(); tick::step(); a}}, 0):
    ask::get(), k -> k 20 + k 18"
    );
    assert_eq!(run(&src).0, ["42"]);
}

#[test]
fn strict_arguments_are_visible_to_the_outer_handler_only() {
    let src = format!(
        "{ASK}my inner(x: [ask] _, n: int) = catch x:
    ask::get(), k -> inner(k n, n+1)
my outer(x: [ask] _) = catch x:
    ask::get(), k -> k 20
outer: inner(ask::get()+ask::get(), ask::get())"
    );
    assert_eq!(run(&src).0, ["41"]);
    let unhandled = src.replace("outer: inner", "inner");
    assert!(matches!(
        compile(&unhandled).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn lists_can_accumulate_in_a_parameter_across_repeated_sends() {
    let src = "act log:
    our add: int -> ()
my h(x: [log] _, seen: list int) = catch x:
    log::add n, k -> h(k (), seen + [n])
    _ -> seen
h({log::add 3; log::add 4}, [])";
    assert_eq!(run(src).0, ["[3, 4]"]);
}
