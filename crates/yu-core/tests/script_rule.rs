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

#[test]
fn case_captures_constrain_the_open_scheme_and_the_arm_scope() {
    let src = r#"use std::text::parse::*
our pair s = case s:
    rule { left = word ":" right = word | right = word "-" left = word } -> (left,right)
    _ -> ("","")
our get s = case s:
    ~"GET {rest = ..}" if rest == "" -> "empty"
    ~"GET {tail = ..}" -> tail
    _ -> "other"
our path r = case r:
    {method: "GET", path: ~"/:id"} -> id
    _ -> "missing"
(pair "a-b", get "GET hello world", path {method: "GET", path:"/foo"})
"#;
    let script = compile(src).unwrap();
    let types: Vec<_> = script
        .schemes()
        .iter()
        .map(|(n, s)| (n.as_str(), s.to_string()))
        .collect();
    assert_eq!(
        types,
        [
            ("pair", "str -> (str, str)".into()),
            ("get", "str -> str".into()),
            ("path", "{method?: str, path?: str} -> str".into())
        ]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        [r#"(("b", "a"), "hello world", "foo")"#]
    );
}

#[test]
fn unused_parser_arms_check_the_input_captures_guard_and_coverage() {
    for (src, cause) in [
        (
            r#"our bad (s:int) = case s: ~":x" -> x, _ -> """#,
            Cause::InconsistentTypes,
        ),
        (
            r#"our bad s = case s: rule { x = word } -> if x: 1 else: 0, _ -> 0"#,
            Cause::InconsistentTypes,
        ),
        (
            r#"our bad s = case s: ~":x" if x -> 1, _ -> 2"#,
            Cause::InconsistentTypes,
        ),
        (
            r#"our bad s = case s: ~":x" -> x"#,
            Cause::NonExhaustiveCase,
        ),
        (
            r#"our bad s = case s: ~":x" -> x, _ -> x"#,
            Cause::Unknown("x".into()),
        ),
    ] {
        assert_eq!(compile(src).err().unwrap().cause, cause, "{src}");
    }
}

#[test]
fn parser_alternatives_share_captures_and_whole_input_aliases() {
    let src = r#"our route s = case s:
    ~"GET :x" | ~"POST :x" as text -> (x,text)
    _ -> ("","")
route "POST docs""#;
    let script = compile(src).unwrap();
    assert_eq!(script.schemes()[0].1.to_string(), "str -> (str, str)");
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        [r#"("docs", "POST docs")"#]
    );
    let bad = r#"our bad s = case s: ~"A :x" | ~"B :y" -> 0, _ -> 1"#;
    assert_eq!(
        compile(bad).err().unwrap().cause,
        Cause::AlternativeBindings
    );
}

#[test]
fn prefix_parser_preserves_grapheme_positions_and_rest() {
    let src = r##"use std::text::parse::*
my scan s = case read_prefix(s, word):
    result::ok found -> (found.value, found.rest)
    result::err _ -> ("", s)
my position s = case read_prefix(s, \() -> {
    token("α\r\n👨‍👩‍👧‍👦")()
    parse::pos()
}):
    result::ok found -> found.value
    result::err _ -> (-1,-1)
scan "α_7!"
scan "#"
position "α\r\n👨‍👩‍👧‍👦!"
position "x"
std::text::str::word_prefix_at "👨‍👩‍👧‍👦hi!" 1
"##;
    assert_eq!(
        run(src).0,
        [
            r#"("α_7", "!")"#,
            r##"("", "#")"##,
            "(2, 2)",
            "(-1, -1)",
            r#""hi""#
        ]
    );
}

#[test]
fn tuple_tests_open_enum_payloads_on_the_matching_path() {
    let src = r#"our add(a:str, b:str) = case (a.to_int, b.to_int):
    (just n, just m) -> n + m
    _ -> 0
(add "2" "4", add "!" "4", add "2" "!", add "!" "!")"#;
    assert_eq!(run(src).0, ["(6, 0, 0, 0)"]);
}
