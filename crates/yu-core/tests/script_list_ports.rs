#![cfg(feature = "syntax")]
//! §4.7, §5.2 and §6.5. List payloads and answers retain their
//! invariant parameter, including after a forwarded request.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut stdout = Vec::new();
    let roots = code.run(&mut stdout, 32).unwrap();
    (roots, String::from_utf8(stdout).unwrap())
}

#[test]
fn each_shallow_resume_forwards_the_next_list_to_the_outer_handler() {
    let src = include_str!("../../../examples/playground/list-ports.yu");
    assert_eq!(run(src).1, "[7, 1, 9, 7, 2, 9]\n");
    let unhandled = src.replace("outer (k (xs + [9]))", "k (xs + [9])");
    assert!(matches!(
        compile(&unhandled).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn guard_failure_keeps_the_original_payload() {
    let src = r#"act batch:
    our change: list int -> list int
my branch(action: [batch] _) = catch action:
    batch::change xs, k if xs[0]==0 -> k [42]
my outer(action:[batch] _) = catch action:
    batch::change xs, k -> k (xs+[9])
outer(branch(batch::change [3]))"#;
    assert_eq!(run(src).0, ["[3, 9]"]);
    assert_eq!(run(&src.replace("change [3]", "change [0]")).0, ["[42]"]);
}

#[test]
fn saved_answers_can_capture_a_payload_and_resume_twice() {
    let src = r#"act batch:
    our change: list int -> list int
my postpone(action:[batch] list int) = catch action:
    batch::change xs, k -> (\ys -> k (xs + ys))
    x -> (\_ -> x)
my finish=postpone (batch::change [1,2])
finish [3]
finish [4]"#;
    assert_eq!(run(src).0, ["[1, 2, 3]", "[1, 2, 4]"]);
    let floats = src.replace("list int", "list float");
    assert_eq!(run(&floats).0, ["[1.0, 2.0, 3.0]", "[1.0, 2.0, 4.0]"]);
    assert!(compile(&src.replace("list int)", "list float)")).is_err());
}

#[test]
fn payload_and_reply_demands_are_separate() {
    let src = r#"act batch:
    our change: list int -> list float
my branch(action: [batch] _) = catch action:
    batch::change xs, k -> k xs
my work n = [0] + batch::change [n]
say (branch (work 7))"#;
    assert!(matches!(
        compile(src).err().unwrap().cause,
        Cause::InconsistentTypes
    ));
    let (roots, trace) = run(&src.replace("k xs", "k [..xs]"));
    assert_eq!(roots, ["()"]);
    // The reply fixes + at list float. The open [0] acquires the
    // same parameter when constructed, before the chunks are joined.
    assert_eq!(trace, "[0.0, 7.0]\n");
    let fixed = src.replace("k xs", "k [..xs]").replace(
        "my work n = [0]",
        "my zeros:list int = [0]\nmy work n = zeros",
    );
    assert!(matches!(
        compile(&fixed).err().unwrap().cause,
        Cause::InconsistentTypes
    ));
    for bad in [
        src.replace("k xs", "k 1"),
        src.replace("k xs", "k [true]"),
        src.replace("k xs", "k [1]")
            .replace("change [n]", "change [false]"),
    ] {
        assert!(compile(&bad).is_err(), "{bad}");
    }
}

#[test]
fn both_normal_and_resuming_arms_constrain_the_result() {
    let mixed = r#"act batch:
    our change: list int -> list int
my h(a:[batch] _) = catch a:
    batch::change xs, k -> ["bad"]
    x -> x
my v: list int = h (batch::change [1])
v"#;
    assert!(compile(mixed).is_err());
    let reverse = r#"act batch:
    our change: list int -> list int
my h(a:[batch] _) = catch a:
    batch::change xs, k -> k xs
    x -> ["bad"]
my v: list int = h (batch::change [1])
v"#;
    assert!(compile(reverse).is_err());
    let conditional = r#"act batch:
    our change: list int -> list int
my h(a:[batch] _) = catch a:
    batch::change xs, k -> if true: k xs else: ["bad"]
my v: list int = h (batch::change [1])
v"#;
    assert!(compile(conditional).is_err());
    assert!(
        compile(&conditional.replace(r#"k xs else: ["bad"]"#, r#"["bad"] else: k xs"#)).is_err()
    );
    let fixed = r#"act batch:
    our change: list float -> list float
my h(a:[batch] _) = catch a:
    batch::change xs, k -> [..[1]]
    x -> x
my v: list float = h (batch::change [1])
v"#;
    assert_eq!(run(fixed).0, ["[1.0]"]);
    assert!(compile(&fixed.replace("[..[1]]", "[..[true]]")).is_err());
}

#[test]
fn general_empty_and_computed_empty_have_different_centers() {
    let src = r#"act p:
    our a: list int -> list int
    our b: list str -> list str
my h(a:[p] _) = catch a:
    p::a xs, k -> k xs
    p::b xs, k -> k xs
my f x = []
my xs = f 3
h (p::a xs)
h (p::b xs)"#;
    assert!(compile(src).is_err());
    assert!(compile(&src.replace("f 3", "if true: [] else: []")).is_err());
    assert_eq!(run(&src.replace("f 3", "[]")).0, ["[]", "[]"]);
}

#[test]
fn callbacks_and_recursive_results_feed_operations() {
    let src = r#"act batch:
    our change: list int -> list int
my h(a:[batch] _) = catch a: batch::change xs, k -> k (xs+[2])
my useit (f: list int -> [batch] list int) = h(f [1])
useit (\x -> batch::change x)"#;
    assert_eq!(run(src).0, ["[1, 2]"]);
    assert_eq!(run(&src.replace("list int", "list rat")).0, ["[1/1, 2/1]"]);
    assert!(compile(&src.replace("[batch] list int", "[batch] list float")).is_err());
    let recursive = r#"act batch:
    our change: list int -> list int
my branch(action: [batch] _) = catch action:
    batch::change xs, k -> branch(k [5])
my run n = if n==0: [1] else: [2] + batch::change (run(n-1))
branch (run 1)"#;
    assert_eq!(run(recursive).0, ["[2, 5]"]);
    let unit = r#"act data:
    our put: list int -> ()
    our get: () -> list str
my put(a:[data] _) = catch a: data::put xs, k -> {say xs; k ()}
my get(a:[data] _) = catch a: data::get(), k -> k ["s"]
my xs = [12]
put(data::put xs)
get(data::get())"#;
    assert_eq!(
        run(unit),
        (
            vec!["()".to_owned(), r#"["s"]"#.to_owned()],
            "[12]\n".to_owned()
        )
    );
}
