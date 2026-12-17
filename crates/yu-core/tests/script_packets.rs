#![cfg(feature = "syntax")]
//! §4.3, §5.1–5.5. Packet fields belong to the suspended computation.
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
fn captured_text_is_frozen_only_on_the_selected_handler_path() {
    let src = r#"use std::text::parse::*
act a:
    our get: () -> int
act b:
    our get: () -> int
my h (e:[a] _) n = catch e:
    a::get(), k -> h (k n) n
    x -> x
my outer (e:[b] _) = catch e:
    b::get(), k -> {say "outer"; k 8}
my test (s:str) = case s:
    ~"ok :t" -> say (outer (h (({text:t,}, t, ">" + t, {say "once"; a::get()}, b::get())) 1))
    _ -> say "miss"
test "ok xyz"
test "not found"
test "ok word""#;
    let expected = "once\nouter\n({text: \"xyz\"}, xyz, >xyz, 1, 8)\nmiss\nonce\nouter\n({text: \"word\"}, word, >word, 1, 8)\n";
    assert_eq!(run(src).1, expected);
    let missing = src.replace("outer (h", "(h");
    assert!(matches!(
        compile(&missing).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn guard_miss_forwards_the_record_and_its_original_continuation() {
    let src = include_str!("../../../examples/playground/record-choice.yu");
    assert_eq!(run(src).1, "[2]\n[4, 6]\n");
    let missed = src.replace("both (skip_zero (work 4))", "skip_zero (work 4)");
    assert!(matches!(
        compile(&missed).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
    let duplicate = src.replace("left: first, right", "left: first, right: first");
    assert_eq!(
        compile(&duplicate).err().unwrap().cause,
        Cause::Duplicate("first".into())
    );
    let case = "case {a:1,b:5}: {a:0,b} -> 1, {b} -> b";
    assert_eq!(run(case).0, ["5"]);
}

#[test]
fn extra_fields_run_once_and_resumptions_share_only_the_live_cell() {
    let src = r#"act choose:
    our pair: {left: int, right: int} -> int
my $shared=1
my both(a:[choose] _) = catch a:
    choose::pair {left, right}, k -> {&shared=10; k left + k right}
my work() =
    my r=choose::pair {right: $shared+1, left: $shared, extra: {say 0; true}}
    &shared=$shared+r
    [$shared]
say (both (work()))
say $shared"#;
    assert_eq!(run(src).1, "0\n[11, 13]\n13\n");
}

#[test]
fn repeated_sends_keep_their_own_field_order() {
    let src = r#"act choose:
    our pair: {left: int, right: int} -> int
my both(a:[choose] _) = catch a:
    choose::pair {left,right}, k -> both (k left) + both (k right)
my work() =
    my a=choose::pair {right:2,left:1}
    my b=choose::pair {left:a+2, right:a+3}
    [a*10+b]
say (both (work()))"#;
    assert_eq!(run(src).1, "[13, 14, 24, 25]\n");
    for wrong in ["left:true", "absent:a+2"] {
        let bad = src.replace("left:a+2", wrong);
        assert_eq!(compile(&bad).err().unwrap().cause, Cause::InconsistentTypes);
    }
}

#[test]
fn tuple_patterns_preserve_positions_and_list_representations() {
    let src = r#"act choose:
    our pair: (int, int) -> int
my both(a:[choose] _) = catch a:
    choose::pair (x,y), k -> both (k x) + both (k y)
my work() =
    my a=choose::pair (1, 2)
    my b=choose::pair (3, 4)
    [a*10+b]
say (both (work()))"#;
    assert_eq!(run(src).1, "[13, 14, 23, 24]\n");
    let bad = src.replace("pair (3, 4)", "pair (3, true)");
    assert_eq!(compile(&bad).err().unwrap().cause, Cause::InconsistentTypes);
    let sequence = r#"act pick:
    our take: (list int, str) -> int
my both(a:[pick] _) = catch a:
    pick::take (xs, name), k -> {say name; k xs[0] + k xs[1]}
say (both (pick::take ([2,3], "two")))"#;
    assert_eq!(run(sequence).1, "two\n5\n");
    assert!(compile(&sequence.replace("[2,3]", "[true,false]")).is_err());
}

#[test]
fn the_inner_handler_only_reads_permitted_packets() {
    let hidden = r#"act choose:
    our pair: {left: int, right: int} -> int
my inner f=catch f():
    choose::pair p,k -> k p.left
my outer(a:[choose] _)=catch a:
    choose::pair p,k -> k p.right
outer (inner (\() -> choose::pair {left:1,right:2}))"#;
    assert_eq!(run(hidden).0, ["2"]);
    let visible = hidden.replace("inner f", "inner (f: () -> [choose] int)");
    assert_eq!(run(&visible).0, ["1"]);
}

#[test]
fn operation_atoms_keep_their_type_inside_parentheses() {
    let template = r#"type score = int
type label = str
act exchange:
    our show: signature
pub send n = exchange::show n
catch send 7:
    exchange::show n, k -> k "%{n}!""#;
    for signature in ["int -> str", "((int)) -> (str)", "(score) -> ((label))"] {
        let src = template.replace("signature", signature);
        let code = compile(&src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
        let (_, ty) = code.schemes().iter().find(|(n, _)| n == "send").unwrap();
        assert_eq!(ty.to_string(), "int -> [exchange] str");
        assert_eq!(code.run(&mut Vec::new(), 32).unwrap(), [r#""7!""#]);
        for wrong in [
            src.replace("= exchange::show n", "= exchange::show true"),
            src.replace(r#"k "%{n}!""#, "k true"),
        ] {
            assert_eq!(
                compile(&wrong).err().unwrap().cause,
                Cause::InconsistentTypes
            );
        }
    }
    let tuple = template.replace("signature", "((score,)) -> ((label))");
    assert!(compile(&tuple).is_err());
}

#[test]
fn grouped_unit_operation_is_deferred_until_application() {
    let init = r#"type empty = unit
act tick:
    our pulse: ((())) -> ((empty))
pub defer = tick::pulse
my ignore f = 7
ignore defer"#;
    let code = compile(init).unwrap();
    let (_, ty) = code.schemes().iter().find(|(n, _)| n == "defer").unwrap();
    assert_eq!(ty.to_string(), "() -> [tick] ()");
    assert_eq!(code.run(&mut Vec::new(), 32).unwrap(), ["7"]);
    assert_eq!(
        run(&format!("{init}\ncatch defer(): tick::pulse(), k -> k ()")).0,
        ["7", "()"]
    );
    assert!(matches!(
        compile(&format!("{init}\ndefer()")).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn request_and_reply_have_independent_product_shapes() {
    let src = r#"act exchange:
    our ask: (int, str) -> (str, (float, int))
our send x = exchange::ask (x, "saved")
catch send 3:
    exchange::ask (a,b), k -> k (b, (a, 7))
    v -> v"#;
    assert_eq!(run(src).0, [r#"("saved", (3.0, 7))"#]);
    for bad in ["(a, (a, 7))", "(b, (a, false))", "(b, a)"] {
        let wrong = src.replace("(b, (a, 7))", bad);
        assert_eq!(
            compile(&wrong).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
    let wrong = src.replace("(b, (a, 7))", "(b, (a, 7, 8))");
    assert_eq!(compile(&wrong).err().unwrap().cause, Cause::Arity);
}

#[test]
fn each_resumption_keeps_its_own_tuple() {
    let src = r#"act choose:
    our ask: () -> (int, int)
my work () =
    my (x, y) = choose::ask()
    [x * 10 + y]
catch work():
    choose::ask(), k -> k (1, 2) + k (3, 4)"#;
    assert_eq!(run(src).0, ["[12, 34]"]);
}

#[test]
fn reply_fields_can_share_a_list_and_include_unit() {
    let src = r#"act ret:
    our give: list int -> (list int, (), list int)
catch ret::give [1,2]:
    ret::give xs, k -> k (xs, (), xs)"#;
    assert_eq!(run(src).0, ["([1, 2], (), [1, 2])"]);
}
