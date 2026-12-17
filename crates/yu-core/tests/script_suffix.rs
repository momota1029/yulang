#![cfg(feature = "syntax")]
//! §5.3. Flattening a procedure or a resumed suffix must not turn
//! alternatives into sequences or drop a genuine second request.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> Vec<String> {
    compile(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut Vec::new(), 64)
        .unwrap()
}

fn unhandled(src: &str) {
    assert!(
        matches!(compile(src).err().unwrap().cause, Cause::Unhandled(_)),
        "{src}"
    );
}

const ASK: &str = r#"act ask:
    our one: () -> int
    our two: () -> int
my both(a:[ask] _) = catch a:
    ask::one(), k -> k 2 + k 3
    ask::two(), k -> k 7 + k 11
"#;

fn once() -> String {
    ASK.replace("k 2 + k 3", "k 2").replace("k 7 + k 11", "k 7")
}

#[test]
fn alternatives_can_be_caught_by_bare_multi_shot_arms() {
    let src = r#"my choose(x:'a,b:bool):int = if b: ask::one() else: ask::two()
both (choose(42,true))
both (choose("x",false))"#;
    let forward = "my relay(x:'b,t:bool):int = choose((x,x),t)\n";
    for x in [
        src.to_owned(),
        format!("{forward}{}", src.replace("both (choose", "both (relay")),
    ] {
        assert_eq!(run(&format!("{ASK}{x}")), ["5", "18"]);
        assert_eq!(
            run(&format!("{ASK}{}", x.replace("x:'a", "x"))),
            ["5", "18"]
        );
    }
}

#[test]
fn shallow_resume_retains_the_second_operation_in_either_source_order() {
    for expr in ["ask::one()+ask::two()", "ask::two()+ask::one()"] {
        let src = format!("{}my pair(x:'a):int = {expr}\n", once());
        unhandled(&format!("{src}both (pair 1)"));
        assert_eq!(run(&format!("{src}both (both (pair 1))")), ["9"]);
        // With two bare resumes, the outer shallow handler catches
        // only the first copy of the second request.
        unhandled(&format!(
            "{ASK}my pair(x:'a):int = {expr}\nboth (both (pair 1))"
        ));
    }
}

#[test]
fn both_entry_points_share_the_same_recursive_region() {
    let src = r#"my choose(x:'a,n:int,b:bool):int =
    if n==0:
        if b: ask::one() else: ask::two()
    else: step((x,x),n-1,b)+1
my step(x:'a,n:int,b:bool):int = choose((1,x),n,b)+10
both (choose(42,3,true))
both (choose("x",2,false))"#;
    let src = format!("{ASK}{src}");
    assert_eq!(run(&src), ["71", "62"]);
    unhandled(&src.replace("+10", "+ask::one()"));
    unhandled(&src.replace("step((x,x),n-1,b)+1", "ask::two()+step((x,x),n-1,b)"));
}

#[test]
fn each_delimiter_consumes_one_occurrence_even_across_procedure_boundaries() {
    for count in 2..=5 {
        let body = vec!["ask::one()"; count].join("+");
        let defs = format!(
            "{}my work(x:'a):int = {body}\nmy relay(x:'a):int = work((x,x))\n",
            once()
        );
        for expr in [&body[..], "work 1", "relay true"] {
            let apply = |n| format!("{defs}{}{}{}", "both (".repeat(n), expr, ")".repeat(n));
            unhandled(&apply(count - 1));
            assert_eq!(run(&apply(count)), [(count * 2).to_string()]);
        }
    }
}

const WRAP: &str = r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 2 + k 3
"#;

#[test]
fn an_inline_helper_does_not_hide_an_operation_dependency() {
    let defs = [
        "my wrap(x:'a):int = both (forward x)",
        "my forward v = send v",
        "my send(x:'b):int = ask::get()",
    ];
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let body = order.map(|i| defs[i]).join("\n");
        let src = format!("{WRAP}{body}\nwrap 42");
        assert_eq!(run(&src), ["5"]);
        assert_eq!(
            run(&src.replace(
                "my forward v = send v",
                "my forward v = go v\nmy go y = send y"
            )),
            ["5"]
        );
        unhandled(&src.replace("both (forward x)", "forward x"));
    }
}

#[test]
fn local_names_do_not_create_back_edges_to_the_enclosing_handler() {
    for callee in [
        "my send(wrap:'b):int = {my y=wrap; ask::get()}",
        "my send(x:'b):int = {my wrap=1;my y=wrap; ask::get()}",
        r"my send(x:'b):int = {my y=(\wrap -> wrap) 1; ask::get()}",
    ] {
        for caller in [
            "my wrap(x:'a):int = both (send x)",
            "my wrap(x:'a):int = both ({my send=send(x);send})",
        ] {
            for body in [format!("{callee}\n{caller}"), format!("{caller}\n{callee}")] {
                assert_eq!(run(&format!("{WRAP}{body}\nwrap 42")), ["5"]);
            }
        }
    }
}

fn with_case(caller: &str, callee: &str) -> [String; 2] {
    let wrap = format!("my wrap(x:'a):int = both ({caller})");
    let send = format!("my send(x:'b):int = {callee}");
    [
        format!("{WRAP}{wrap}\n{send}\nwrap 42"),
        format!("{WRAP}{send}\n{wrap}\nwrap 42"),
    ]
}

#[test]
fn arm_binders_do_not_introduce_recursive_handler_dependencies() {
    for body in [
        "case 1: wrap if wrap == 1 -> ask::get(), _ -> ask::get()",
        "case (1,2): (wrap, _) -> ask::get()+wrap-1",
        "case 1: 1 | 2 as wrap -> ask::get()+wrap-1, _ -> ask::get()",
        "case (:id 1): :id wrap -> ask::get()+wrap-1",
        "catch ask::get(): ask::get(), wrap -> wrap (ask::get())",
    ] {
        for src in with_case("send x", body) {
            assert_eq!(run(&src), ["5"]);
        }
    }
    let clause = "catch relay::put 1: relay::put wrap, k -> k (ask::get() + wrap - 1)";
    for src in with_case("send x", clause) {
        let source = format!("act relay:\n    our put: int -> int\n{src}");
        assert_eq!(run(&source), ["5"]);
    }
}

#[test]
fn an_effectful_arm_or_guard_runs_in_the_enclosing_frame() {
    for (caller, expected) in [
        ("case 1: send if false -> send, _ -> send x", "5"),
        ("case 1: 0 as send -> send, _ -> send x", "5"),
        ("{my n=(case 1: send -> send);send x}", "5"),
        ("case 1: 0 -> send x, _ -> 0", "0"),
        ("case 1: 1 if send x == 2 -> 10, _ -> 20", "30"),
    ] {
        for src in with_case(caller, "ask::get()") {
            assert_eq!(run(&src), [expected]);
        }
    }
    for src in with_case("case 1: 1 -> send x", "ask::get()") {
        assert_eq!(compile(&src).err().unwrap().cause, Cause::NonExhaustiveCase);
    }
    for src in with_case("case 1: 1 -> send x, _ -> missing x", "ask::get()") {
        assert_eq!(
            compile(&src).err().unwrap().cause,
            Cause::Unknown("missing".into())
        );
    }
}

#[test]
fn the_scrutinee_guard_and_body_suspend_at_distinct_sites() {
    let case = "case (send x): 2 if send x == 2 -> send x, _ -> 20";
    for src in with_case(case, "ask::get()") {
        let shallow = src.replace("k 2 + k 3", "k 2");
        unhandled(&shallow);
        unhandled(&shallow.replace("wrap 42", "both (wrap 42)"));
        assert_eq!(
            run(&shallow.replace("wrap 42", "both (both (wrap 42))")),
            ["2"]
        );
        // The two failure branches each contribute 20. The final
        // successful arm is resumed with both replies, 2 and 3.
        let all = src.replace("k 2 + k 3", "both (k 2) + both (k 3)");
        assert_eq!(run(&all), ["45"]);
    }
}

const CALLS: &str = r#"act ask:
    our get: () -> int
my once(a:[ask] _) = catch a:
    ask::get(), k -> k 2
my send(x:'a):int = ask::get()
my twice(x:'b):int = send x + send(x)
"#;

#[test]
fn shared_senders_keep_the_number_of_sequential_calls() {
    let defs = format!(
        "{CALLS}my four(x:'c):int = twice x + twice x\nmy eight(x:'d):int = four x + four x\n"
    );
    for (name, n) in [("twice", 2), ("four", 4), ("eight", 8)] {
        let surround = |k| format!("{defs}{}{name} 1{}", "once(".repeat(k), ")".repeat(k));
        unhandled(&surround(n - 1));
        assert_eq!(run(&surround(n)), [(n * 2).to_string()]);
    }
}

#[test]
fn alternative_calls_share_a_suffix_without_becoming_sequential() {
    let mut defs = format!("{CALLS}my f0(x:'a,b:bool):int = twice x\n");
    for i in 0..10 {
        defs.push_str(&format!(
            "my f{}(x:'a,b:bool):int = if b: f{i}(x,false) else: f{i}(x,true)\n",
            i + 1,
        ));
    }
    for b in [true, false] {
        unhandled(&format!("{defs}once(f10(1,{b}))"));
        assert_eq!(run(&format!("{defs}once(once(f10(1,{b})))")), ["4"]);
    }
}

#[test]
fn two_resumes_copy_only_the_one_remaining_request() {
    let mut defs = format!("{CALLS}my fan(a:[ask] _) = catch a:\n    ask::get(), k -> k 3 + k 5\n");
    let mut prev = "twice".to_owned();
    // Each stage catches one of two requests and emits the other twice.
    for (i, value) in [12, 28, 60, 124].into_iter().enumerate() {
        let name = format!("step{i}");
        defs.push_str(&format!("my {name}(x:'a):int = fan({prev} x)\n"));
        unhandled(&format!("{defs}once({name} 1)"));
        assert_eq!(
            run(&format!("{defs}once(once({name} 1))")),
            [value.to_string()]
        );
        prev = name;
    }
}

fn enclosing(action: &str, arm: &str, value: &str, depth: usize) -> String {
    let prefix = "outer(".repeat(depth);
    let end = ")".repeat(depth);
    format!(
        "act ask:
    our get: () -> int
act more:
    our get: () -> int
my work(x:'a):int = {action}
my h(a:[ask] _) = catch a:
    ask::get(), k -> {arm}
    x -> {value}
my outer(a:[more] _) = catch a: more::get(), k -> k 5
{prefix}h(work 42){end}"
    )
}

#[test]
fn a_later_send_in_the_same_call_can_transfer_to_another_arm() {
    // The first source order used to pass the checker but fail at
    // run time with an unhandled request after the first resume.
    for action in ["more::get()+ask::get()", "ask::get()+more::get()"] {
        for arm in ["more::get() + k 1", "more::get() + h(k 1)"] {
            unhandled(&enclosing(action, arm, "x", 1));
            assert_eq!(run(&enclosing(action, arm, "x", 2)), ["11"]);
        }
    }
}

#[test]
fn only_a_remaining_interception_can_run_the_arm_again() {
    for arm in [
        "k 1 + k 2",
        "k 1 + h(k 2)",
        "h(k 1) + k 2",
        "h(k 1) + h(k 2)",
    ] {
        for (action, n, value) in [
            ("more::get()+ask::get()", 1, "13"),
            ("ask::get()+more::get()", 2, "13"),
            ("more::get()+ask::get()+more::get()", 3, "23"),
        ] {
            unhandled(&enclosing(action, arm, "x", n - 1));
            assert_eq!(run(&enclosing(action, arm, "x", n)), [value]);
        }
    }
}

#[test]
fn each_reinstallation_runs_the_return_arm_after_the_raw_suffix() {
    let action = "ask::get()+more::get()";
    let value = "x + more::get()";
    for (arm, n, result) in [
        ("k 1 + k 2", 2, "13"),
        ("h(k 1) + k 2", 3, "18"),
        ("k 1 + h(k 2)", 3, "18"),
        ("h(k 1) + h(k 2)", 4, "23"),
    ] {
        unhandled(&enclosing(action, arm, value, n - 1));
        assert_eq!(run(&enclosing(action, arm, value, n)), [result]);
    }
}

const GRAB: &str = r"act ask:
    our get: () -> int
our grab(x: [_] int) = catch x:
    ask::get(), k -> k
    v -> \_ -> v
our g h =
    my k = grab (ask::get() + h 0)
    k 1
";

#[test]
fn an_escaped_suffix_is_not_a_predecessor_of_its_own_resume() {
    let once = r"catch (g (\i -> ask::get() * 100)): ask::get(), k -> k 5";
    assert_eq!(run(&format!("{GRAB}{once}")), ["501"]);
    let deep = r"our deep(x: [_] _) = catch x:
    ask::get(), k -> deep (k 5)
deep (g (\i -> ask::get() * 100))";
    assert_eq!(run(&format!("{GRAB}{deep}")), ["501"]);
    for use_k in ["k 1 + k 2", "k 1 + h 0"] {
        unhandled(&format!("{}{once}", GRAB.replace("k 1", use_k)));
    }
    // The conservative row is still required when the suffix is discarded.
    let ignore = GRAB.replace("k -> k", r"k -> \_ -> 1");
    unhandled(&format!(r"{ignore}g (\i -> ask::get() * 100)"));
}

#[test]
fn a_path_around_the_cut_still_exposes_both_requests() {
    unhandled(
        r"act ask:
    our get: () -> int
our grab(x: [_] int) = catch x:
    ask::get(), k -> k
    v -> \_ -> v
our g (b: bool, h) =
    my k = grab ((if b: ask::get() else: 0) + h 0 + h 1)
    k 1
catch (g (false, \i -> ask::get() * 100)): ask::get(), k -> k 5",
    );
}
