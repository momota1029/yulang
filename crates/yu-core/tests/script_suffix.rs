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
