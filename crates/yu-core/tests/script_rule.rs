#![cfg(feature = "syntax")]
//! §9. Prefix choice commits before the whole-input check.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let mut out = Vec::new();
    let roots = compile(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut out, 100)
        .unwrap();
    (roots, String::from_utf8(out).unwrap())
}

#[test]
fn captures_consume_a_whole_word_and_rest_may_be_empty() {
    let src = r#"use std::text::parse::*
my request(source: str): str = case source:
    ~"GET :resource" -> resource
    _ -> "no match"
request "GET users"
request "GET user_2"
request "GET users now"
request "GET "
request "GET ."
case ":tag": ":tag" -> 1, _ -> 0
case "GET /users/42/edit":
    ~":method /:resource/{tail = ..}" -> method + "/" + resource + "/" + tail
    _ -> "no match"
case "foo": ~"foo{t = ..}" -> t, _ -> "bad"
"#;
    assert_eq!(
        run(src).0,
        [
            r#""users""#,
            r#""user_2""#,
            r#""no match""#,
            r#""no match""#,
            r#""no match""#,
            "1",
            r#""GET/users/42/edit""#,
            r#""""#
        ]
    );
}

#[test]
fn choices_backtrack_before_success_and_repetition_is_greedy() {
    for (rule, text, expected) in [
        (r#""a" | "ab""#, "ab", "0"),
        (r#""a" "c" | "ab""#, "ab", "1"),
        (r#""a"* "a""#, "aaa", "0"),
        (r#""a"+ "b"?"#, "aaab", "1"),
        (r#""a"+ "b"?"#, "", "0"),
        (r#""a"* "b"?"#, "", "1"),
    ] {
        let src = format!(r#"case "{text}": rule {{ {rule} }} -> 1, _ -> 0"#);
        assert_eq!(run(&src).0, [expected], "{src}");
    }
    let src = r#"case "ab-x": rule { left = word ":" right = word | right = word "-" left = word } -> left + right, _ -> "no""#;
    assert_eq!(run(src).0, [r#""xab""#]);
}

#[test]
fn parsers_are_values_and_each_execution_reads_the_current_input() {
    let src = r#"my matches p s = case s: ~"{p}" -> true, _ -> false
my p = rule { "a" | "z" }
matches p "z"
matches p "za"
matches (~"GET :resource") "GET users"
my get s = case s: ~"GET :x" -> x, _ -> "no"
my $s = "GET a"
for i in 1..2:
    say: get $s
    &s = "GET b""#;
    let (roots, text) = run(src);
    assert_eq!(roots, ["true", "false", "true", "()"]);
    assert_eq!(text, "a\nb\n");
}

#[test]
fn guard_sees_only_committed_captures() {
    let src = r#"case "abc":
    ~"z:x" if ({say 1; true}) -> x,
    ~":x" if ({say x; false}) -> "bad",
    _ -> "ok""#;
    let (roots, writes) = run(src);
    assert_eq!(roots, [r#""ok""#]);
    assert_eq!(writes, "abc\n");
    for src in [
        r#"case "a": ~":x" -> x"#,
        r#"case "a": ~":x" -> x, _ if true -> "bad""#,
    ] {
        assert_eq!(compile(src).err().unwrap().cause, Cause::NonExhaustiveCase);
    }
    for src in [
        r#"case 1: ~":x" -> x, _ -> """#,
        r#"case "ab": ~":x:y" -> x, _ -> """#,
        r#"case "a-b": ~":x-:x" -> x, _ -> """#,
        r#"case "ab": ~"{x = ..}b" -> x, _ -> """#,
        r#"case "ab": ~":x" -> x, _ -> x"#,
        r#"my ~":x" = "abc""#,
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}
