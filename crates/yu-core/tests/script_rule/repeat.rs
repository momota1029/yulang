//! §9. Repetition executes through the same parser values and handler
//! boundaries in prefix and pattern position.
use super::{Cause, Prelude, compile, run};

#[test]
fn parser_choices_and_groups_accumulate_return_values_in_input_order() {
    let src = r#"use std::text::parse::*
my a() = {token "a" (); 1}
my b() = {token "b" (); 2}
my scan (p: () -> [parse] _) s = case read_prefix s p:
    result::ok r -> say (r.value,r.rest)
    result::err _ -> say "miss"
scan (rule { (a | b)+ }) "aba!"
scan (rule { a+ }) "!"
scan (rule { a* }) "!"
case "a,b,c!":
    rule { xs = (word ",")* x = word "!" } -> say (xs,x)
    _ -> say "miss"
case "aa": rule { x = "a"+ } -> say x, _ -> say "miss""#;
    assert_eq!(
        run(src).1,
        "([1, 2, 1], !)\nmiss\n([], !)\n([a, b], c)\n[(), ()]\n"
    );
}

#[test]
fn repeated_items_pass_through_parser_arguments_and_result_records() {
    let src = r#"use std::text::parse::*
my part() = {my w = word(); token "," (); w}
my parse_all (p: () -> [parse] _) s = case s:
    rule { xs = p*? x = word "!" } -> (xs,x)
    _ -> ([],"miss")
say: parse_all part "a,b,c!"
case read_prefix "a,b,c!" (rule { parts = part* final = word? }):
    result::ok r -> say (r.value.parts,r.value.final,r.rest)
    result::err _ -> say "miss""#;
    assert_eq!(run(src).1, "([a, b], c)\n([a, b], just \"c\", !)\n");
}

#[test]
fn lazy_attempts_keep_external_effects_and_restore_the_entire_cursor() {
    let src = r#"use std::text::parse::*
my finish() = {say: parse::pos();token "x" ();true}
case "👩‍💻\r\nか\u{3099}x":
    rule { xs = .. end = finish } -> say (xs,end)
    _ -> say "miss"
my fails() = {token "a" (); say: parse::pos(); token "b" (); 9}
case "aaa":
    rule { maybe = fails? "aaa" } -> say maybe
    _ -> say "miss""#;
    assert_eq!(
        run(src).1,
        "(1, 1)\n(1, 2)\n(2, 1)\n(2, 2)\n(👩‍💻\r\nか\u{3099}, true)\n(1, 2)\nnil\n"
    );
}

#[test]
fn whole_input_extends_the_same_alternative_without_replaying_a_prefix() {
    let src = r#"use std::text::parse::*
my a() = {token "a" (); 1}
my end_a() = {say: parse::pos(); token "a" (); 8}
case "aaa":
    rule { xs = a+? x = end_a } -> say (xs,x)
    _ -> say "miss"
case read_prefix "aaa" (rule { xs = a*? x = end_a }):
    result::ok r -> say (r.value.xs,r.value.x,r.rest)
    result::err _ -> say "miss"
case "ab": rule { xs = a*? "a" | xs = a*? "b" } -> say xs, _ -> say "committed"
case "ab": rule { xs = a*? "x" | xs = a*? "b" } -> say xs, _ -> say "miss""#;
    assert_eq!(
        run(src).1,
        "(1, 2)\n(1, 3)\n([1, 1], 8)\n(1, 1)\n([], 8, aa)\ncommitted\n[1]\n"
    );
}

#[test]
fn empty_success_terminates_repetition_and_never_retries_the_same_suffix() {
    let src = r#"use std::text::parse::*
my empty() = { say "empty"; 3 }
case "": rule { xs = empty* } -> say xs, _ -> say "miss"
case "": rule { xs = empty+ } -> say xs, _ -> say "miss"
case "a": rule { xs = empty*? "a" } -> say xs, _ -> say "miss"
case "a": rule { xs = empty+? "a" } -> say xs, _ -> say "miss"
case "a": rule { xs = empty*? "b" } -> say xs, _ -> say "miss""#;
    assert_eq!(
        run(src).1,
        "empty\n[3]\nempty\n[3]\n[]\nempty\n[3]\nempty\nmiss\n"
    );
}

#[test]
fn only_parse_failures_are_local_to_the_attempt() {
    let src = r#"use std::text::parse::*
act ask:
    pub next: () -> str
my counted() = {my w = parse::item().to_string; w + ask::next()}
our all s = case s: rule { xs = counted* } -> xs, _ -> []
my h (p:[ask] _) = catch p: ask::next(), k -> h: k "!"
say: h: all "abc""#;
    assert_eq!(run(src).1, "[a!, b!, c!]\n");
    let bare = src.replace("say: h: all", "say: all");
    assert!(matches!(
        compile(&bare).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn unused_functions_check_capture_types_and_helper_names_are_private() {
    for body in [
        "our bad s = case s: rule { xs = word* } -> if xs: 1 else: 0, _ -> 0",
        "our bad s = case s: rule { xs = word? } -> if xs: 1 else: 0, _ -> 0",
        "our bad s = case s: rule { xs = word* | x = word* } -> 1, _ -> 0",
        "say: rule_trial word",
        "say: std::text::parse::rule_trial word",
    ] {
        let src = format!("use std::text::parse::*\n{body}");
        assert!(compile(&src).is_err(), "{src}");
    }
    let src = r#"use std::text::parse::*
my rule_trial p = false
my rule_gather p = false
case "abc": rule { xs = word* } -> say xs, _ -> say "miss""#;
    assert_eq!(run(src).1, "[abc]\n");
}

#[test]
fn pattern_only_loading_keeps_the_handler_and_the_layouts_private() {
    let pattern = r#"case "ab": rule { xs = word* } -> say xs, _ -> say "miss""#;
    let prelude = Prelude::standard().unwrap();
    for name in [
        "word()",
        "read_prefix \"abc\" word",
        "parse::item()",
        "std::text::parse::parse::item()",
        "char {text:\"c\"}",
        "str_error {line:1, column:1, unexpected:nil, expected:[], message:[]}",
    ] {
        let src = format!("{pattern}\n{name}");
        assert!(prelude.compile_script(src.clone().into()).is_err(), "{src}");
    }
    let src = r#"struct char {value:int}
struct str_error {code:str}
my read_prefix (s:str) = "local"
act parse:
    pub item: () -> int
my capture (run:[parse] _) = catch run: parse::item(), k -> k 17
say: capture: parse::item()
say: (char {value:1}).value
say: (str_error {code:"L"}).code
say: read_prefix ""
case "a,b,c":
    rule { xs = (word ",")* x = word } -> say (xs,x)
    _ -> say "miss"
our at (s:str) = case s: rule { x = word? } -> x, _ -> nil
say: at ""
say: at "abc""#;
    assert_eq!(
        run(src).1,
        "17\n1\nL\nlocal\n([a, b], c)\nnil\njust \"abc\"\n"
    );

    // The same prelude must survive changes of import mode.
    for use_line in ["", "use std::text::parse::*\n", ""] {
        let mut out = Vec::new();
        prelude
            .compile_script(format!("{use_line}{pattern}").into())
            .unwrap()
            .run(&mut out, 100)
            .unwrap();
        assert_eq!(out, b"[ab]\n");
    }
}
