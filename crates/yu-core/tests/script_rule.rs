#![cfg(feature = "syntax")]
//! §9. Prefix choice commits before the whole-input check.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

#[path = "script_rule/repeat.rs"]
mod repeat;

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
fn parser_exports_keep_the_same_identity_in_linked_scripts() {
    let read = r#"case read_prefix "abc!" word:
    result::ok hit -> say hit.value.len
    result::err _ -> say "miss""#;
    for imports in [
        "use std::text::parse::*\nmod helper:\n    pub one=1",
        "use std::text::parse::word\nuse std::text::parse::read_prefix",
        "mod words:\n    pub use std::text::parse::{word,read_prefix}\nuse words::*",
    ] {
        let src = format!("{imports}\n{read}");
        assert_eq!(run(&src).1, "3\n", "{src}");
    }
    let src = format!(
        "use std::stats::series::rolling_mean\nuse std::text::parse::*\n{read}
say: rolling_mean 2 [1.0,3.0,5.0]"
    );
    assert_eq!(run(&src).1, "3\n[2.0, 4.0]\n");
}

#[test]
fn selecting_parser_bindings_keeps_unimported_names_private() {
    let lib = Prelude::standard().unwrap();
    for (imports, missing) in [
        ("use std::text::parse::word", "read_prefix"),
        ("use std::text::parse::* without word", "word"),
        (
            "mod child:\n    use std::text::parse::*\n    pub x=42",
            "word",
        ),
        ("use std::text::parse::rule_trial", "rule_trial"),
    ] {
        let src = format!("{imports}\n{missing}");
        for err in [
            lib.inspect_script(src.clone().into()).err().expect(imports),
            lib.compile_script(src.into()).err().expect(imports),
        ] {
            assert_eq!(err.cause, Cause::Unknown(missing.into()), "{imports}");
        }
    }
    assert_eq!(
        run("mod std:\n    pub mod text:\n        pub mod parse:\n            pub word=42\nuse std::text::parse::word\nword").0,
        ["42"]
    );
}

#[test]
fn parser_types_and_operations_follow_their_imports() {
    for import in [
        "use std::text::parse::*\nmod helper:\n    pub a=5",
        "use std::text::parse::str_error",
    ] {
        let src = format!(
            "{import}
my line(e:str_error) = e.line
line: str_error {{line:7,column:1,unexpected:nil,expected:[],message:[]}}"
        );
        assert_eq!(run(&src).0, ["7"]);
    }
    for (import, name) in [
        ("use std::text::parse::*\nmod helper:\n    pub a=5", "parse"),
        ("use std::text::parse::{parse,read_prefix}", "parse"),
        (
            "mod child:\n    pub use std::text::parse::parse as pa\n    pub use std::text::parse::read_prefix\nuse child::*",
            "pa",
        ),
    ] {
        let src = format!(
            r#"{import}
my rd() = {name}::item()
case read_prefix "abc" rd: result::ok hit -> say hit.value.to_string, _ -> say "miss""#
        );
        assert_eq!(run(&src).1, "a\n");
    }
    for import in [
        "use std::text::parse::* without parse",
        "use std::text::parse::word",
        "mod child:\n    use std::text::parse::*\n    pub x=7",
    ] {
        let src = format!("{import}\nparse::item()");
        assert_eq!(
            compile(&src).err().expect(import).cause,
            Cause::Unknown("parse".into())
        );
    }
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
fn string_patterns_and_rule_tokens_decode_literal_escapes() {
    let src = r#"our escaped s = case s:
    "a\nb" -> true
    _ -> false
escaped "a\nb"
escaped "a\\nb"
escaped "a\nb!"
case "\t\"": rule { "\t\"" } -> true, _ -> false
case "x\\tail": rule { "x\\tail" } -> true, _ -> false
case "a\nb!": rule { "a\nb" } -> true, _ -> false
"#;
    let script = compile(src).unwrap();
    assert_eq!(script.schemes()[0].1.to_string(), "str -> bool");
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        ["true", "false", "false", "true", "true", "false"]
    );
    let prefix = r#"use std::text::parse::*
my next() = word()
my mark = rule { "a\nb" value = next }
case read_prefix "a\nbrest!" mark:
    result::ok found -> (found.value.value, found.rest)
    result::err _ -> ("", "")"#;
    assert_eq!(run(prefix).0, [r#"("rest", "!")"#]);
    assert_eq!(run(r#""a%{1}" == "a1""#).0, ["true"]);
    assert!(compile(r#"case "a1": rule { "a%{1}" } -> true, _ -> false"#).is_err());
}

#[test]
fn an_escaped_quote_can_stand_anywhere_in_a_string() {
    for (src, output) in [
        (r#"say "a\"b""#, "a\"b\n"),
        (r#"say "\"b\"""#, "\"b\"\n"),
        (r#"say "\\\"b""#, "\\\"b\n"),
        ("say \"\\\"a\nb\"", "\"a\nb\n"),
        (r#"say "%{"x\"y"}\"z""#, "x\"y\"z\n"),
        (r#"say """a\"""b""""#, "a\"\"\"b\n"),
    ] {
        assert_eq!(run(src).1, output, "{src}");
    }
    let src = r#"our quoted s = case s:
    "a\"b" -> true
    _ -> false
quoted "a\"b"
quoted "ab"
case "a\"b!": rule { "a\"b" "!" } -> true, _ -> false"#;
    assert_eq!(run(src).0, ["true", "false", "true"]);
    // The backslash escapes the last quote, which leaves the string open.
    assert!(compile(r#"say "a\""#).is_err());
}

#[test]
fn unicode_escapes_decode_one_scalar_in_expressions_and_static_tokens() {
    let src = r#"pub face () = "\u{1F600}"
face() == "😀"
case "😀":
    "\u{1f600}" -> true
    _ -> false
case "好!":
    rule { "\u{597D}" } -> true
    _ -> false
case "好":
    rule { "\u{597D}" } -> true
    _ -> false
case "😀":
    "\\u{1F600}" -> true
    _ -> false"#;
    let script = compile(src).unwrap();
    assert_eq!(script.schemes()[0].1.to_string(), "() -> str");
    assert_eq!(run(src).0, ["true", "true", "false", "true", "false"]);
    assert_eq!(
        run(r#"say "\u{D7FF}\u{E000}\u{10FFFF}""#).1,
        "\u{D7FF}\u{E000}\u{10FFFF}\n"
    );
    assert_eq!(run(r#"say "\0\n\r\t""#).1, "\0\n\r\t\n");
    assert_eq!(run(r#"say "\"""#).1, "\"\n");
    assert_eq!(run(r#"say "\\""#).1, "\\\n");
    assert_eq!(run(r#"say "\u{25}{missing}""#).1, "%{missing}\n");
}

#[test]
fn multiline_text_uses_physical_lines_before_decoding_holes_and_escapes() {
    let src = r#"my part n = { say n; n }
my a = """
    one
      two
    """
my b = """
    one
      two"""
say (a == b)
say """
       more


    \u{03BB}\n  %{part 1}
      %04x{part 15 + (
        0
    )} z
    """
case "a\n  b":
    """
    a
      b
    """ -> true
    _ -> false
case "好":
    rule { """
        \u{597D}
        """ } -> true
    _ -> false"#;
    let (roots, out) = run(src);
    assert_eq!(out, "true\n1\n15\n   more\n\n\nλ\n  1\n  000f z\n");
    assert_eq!(roots, ["()", "()", "true", "true"]);
    assert!(
        compile("case \"x\": rule { \"\"\"\n  %{\"x\"}\n  \"\"\" } -> true, _ -> false").is_err()
    );
}

#[test]
fn heredoc_blank_lines_and_line_endings_keep_their_positions() {
    for (body, expected) in [
        ("\n  a\n    b\n  ", "a\n  b"),
        ("\n    a\n \n  b", "  a\n\nb"),
        ("\n\n  a\n\n  ", "\na\n"),
        ("\n  \n  ", ""),
        ("\n    ", ""),
        ("\r\n\tx\r\n\t y\r\n\t", "x\r\n y"),
        ("\r  x\r    y\r  ", "x\r  y"),
        ("\n    %{1}  \n  x", "  1  \nx"),
        ("\n  a%{2}  b\n  ", "a2  b"),
        ("\n %{\"\"\"\n    inside\n    \"\"\"}\n ", "inside"),
        ("\n  a\\nb\n  ", "a\nb"),
    ] {
        let src = format!("say \"\"\"{body}\"\"\"");
        assert_eq!(run(&src).1, format!("{expected}\n"), "{src:?}");
    }
}

#[test]
fn malformed_unicode_and_static_interpolation_are_rejected() {
    for literal in [
        r#""\u{}""#,
        r#""\u{xyz}""#,
        r#""\u{+41}""#,
        r#""\u{41""#,
        r#""\u{D800}""#,
        r#""\u{DFFF}""#,
        r#""\u{110000}""#,
        r#""\u{100000000}""#,
    ] {
        for src in [
            literal.to_owned(),
            format!(r#"case "x": {literal} -> true, _ -> false"#),
            format!(r#"case "x": rule {{ {literal} }} -> true, _ -> false"#),
        ] {
            assert!(compile(&src).is_err(), "{src}");
        }
    }
    for src in [
        r#"case "x": "\u{78}%{missing}" -> true, _ -> false"#,
        r#"case "x": rule { "\u{78}%{missing}" } -> true, _ -> false"#,
    ] {
        let error = compile(src).err().unwrap();
        // A static literal is rejected without resolving an interpolation.
        assert!(matches!(error.cause, Cause::Unsupported(_)), "{error:?}");
    }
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
fn literal_tokens_match_only_complete_graphemes_of_the_input() {
    for (text, rule, expected) in [
        (r"e\u{301}", r#""e" "\u{301}""#, "0"),
        (r"e\u{301}", r#"word "\u{301}""#, "0"),
        (r"か\u{3099}", r#""か" | "か\u{3099}""#, "1"),
        (r"e\u{301}e\u{301}", r#""e\u{301}"+"#, "1"),
        (r"\r\n", r#""\r" "\n""#, "0"),
        (r"\r\n", r#""\r\n""#, "1"),
        ("👩‍🔬", r#""👩" .."#, "0"),
        ("🇦🇧🇨", r#""🇦🇧" "🇨""#, "1"),
        ("🇦🇧🇨", r#""🇦" "🇧🇨""#, "0"),
        ("が", r#""か\u{3099}""#, "0"),
    ] {
        let src = format!(r#"case "{text}": rule {{ {rule} }} -> 1, _ -> 0"#);
        assert_eq!(run(&src).0, [expected], "{src}");
    }
    let src = r#"use std::text::parse::*
my group = rule { "e" | "e\u{301}" }
case "Hi e\u{301}!": rule { "Hi " group rest = .. } -> rest, _ -> "bad"
my mark = rule { "\u{301}" }
case "e\u{301}!": rule { word mark .. } -> "bad", _ -> "not matched"
case read_prefix "か\u{3099}!" (token "か\u{3099}"):
    result::ok found -> found.rest
    result::err _ -> "bad"
case read_prefix "か\u{3099}!" (token "か"):
    result::ok _ -> "bad"
    result::err _ -> "not matched"
"#;
    assert_eq!(
        run(src).0,
        [r#""!""#, r#""not matched""#, r#""!""#, r#""not matched""#]
    );
}

#[test]
fn embedded_rules_discard_their_fields_and_keep_original_input_cuts() {
    let src = r#"use std::text::parse::*
my part = rule { key = word "=" value = word ";" }
my read s = case s:
    rule { part+ a = word "," b = word "," c = word "," d = word "," e = word } -> (a,b,c,d,e)
    _ -> ("","","","","")
say: read "x=ok;猫=二;A,B,C,D,E"
say: read "x=ok;猫=二;A,B,C,D,E!"
my header = rule { left = word "=" right = word "!" | right = word "=" left = word ";" }
my rest s = case s:
    rule { header "e" tail = .. } -> tail
    rule { header "e\u{301}" tail = .. } -> tail
    _ -> "miss"
say: rest "a=b;e\u{301}猫"
say: rest "a=b!end"
say: rest "a=b?end""#;
    assert_eq!(run(src).1, "(A, B, C, D, E)\n(, , , , )\n猫\nnd\nmiss\n");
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
    // §9.2 now permits an interior rest. Only the successful split binds x.
    assert_eq!(
        run(r#"case "ab": ~"{x = ..}b" -> x, _ -> """#).0,
        [r#""a""#]
    );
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

#[test]
fn named_parser_returns_its_result_and_preserves_unhandled_effects() {
    let src = r#"use std::text::parse::*
act ask:
    pub get: () -> str
our size() = word().len
our parsed s = case s: rule { n = size } -> n, _ -> -1
our decorate s = case s: ~"{x = custom}" -> x, _ -> "miss"
my custom() = {my w = word(); w + ask::get()}
my h (x:[ask] _) = catch x: ask::get(), k -> k "!"
(parsed "abc", parsed "!", parsed "abc!", h: decorate "abc")
"#;
    let script = compile(src).unwrap();
    let types: Vec<_> = script
        .schemes()
        .iter()
        .map(|(_, s)| s.to_string())
        .collect();
    assert_eq!(
        types,
        ["() -> [parse] int", "str -> int", "str -> [ask] str"]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        [r#"(3, -1, -1, "abc!")"#]
    );
}

#[test]
fn grouped_parser_captures_bind_only_the_outer_fields() {
    let src = r#"use std::text::parse::*
my size() = word().len
our group s = case s:
    rule { pair = (left = (word) ":" nested = (right = word "-" end = size)) } -> (pair.left, pair.nested.right, pair.nested.end)
    _ -> ("","",0)
(group "a:b-cde",group "a:b-c!",group "a:b-")
"#;
    let script = compile(src).unwrap();
    assert_eq!(script.schemes()[0].1.to_string(), "str -> (str, str, int)");
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        [r#"(("a", "b", 3), ("", "", 0), ("", "", 0))"#]
    );
    for (body, expected) in [
        ("x", Cause::Unknown("x".into())),
        ("if pair.x: 1 else: 0", Cause::InconsistentTypes),
    ] {
        let bad = format!(
            r#"use std::text::parse::*
my custom() = word()
our bad s = case s: rule {{ pair = (x = custom) }} -> {body}, _ -> 0"#
        );
        assert_eq!(compile(&bad).err().unwrap().cause, expected);
    }
}

#[test]
fn rejected_named_parser_and_leftover_input_skip_the_guard() {
    let src = r#"use std::text::parse::*
my reject(): [parse] str = parse::expected "fail"
my custom() = {my w = word(); w + "!"}
my route s = case s:
    ~"{x = reject}" -> x
    ~"a{x = custom}" | ~"b{x = custom}" if ({say x; true}) -> x
    _ -> "miss"
(route "afoo",route "bbar",route "baz!",route "a!")"#;
    let (roots, writes) = run(src);
    assert_eq!(roots, [r#"("foo!", "bar!", "miss", "miss")"#]);
    assert_eq!(writes, "foo!\nbar!\n");
}

#[test]
fn a_sequence_can_also_run_as_a_prefix_parser_value() {
    let src = r#"use std::text::parse::*
my decorate() = {my w = word(); w + "!"}
my parser = rule { key = decorate "=" value = word }
case read_prefix "name=alice;rest" parser:
    result::ok found -> (found.value.key, found.value.value, found.rest)
    result::err _ -> ("", "", "")"#;
    assert_eq!(run(src).0, [r#"("name!", "alice", ";rest")"#]);
}

#[test]
fn parse_infers_the_string_handler_arguments_and_preserves_their_positions() {
    let src = r#"use std::text::parse::*
our short(): [parse] str = word()
our explicit(): [parse char str_error (int, int) (str, int, int)] str = word()
our partial(): [parse _ str_error _ (str,int,int)] str = word()
our character() = parse::item()
our text() = (parse::item()).to_string
our save() = parse::snapshot()
my read s = case s:
    ~"{x = explicit}" -> x
    _ -> "?"
(read "abc", read "abc!")
"#;
    let script = compile(src).unwrap();
    let types: Vec<_> = script
        .schemes()
        .iter()
        .map(|(_, s)| s.to_string())
        .collect();
    assert_eq!(
        types,
        [
            "() -> [parse] str",
            "() -> [parse] str",
            "() -> [parse] str",
            "() -> [parse] char",
            "() -> [parse] str",
            "() -> [parse] (str, int, int)"
        ]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        [r#"("abc", "?")"#]
    );
}

#[test]
fn parse_snapshot_restores_the_input_and_both_coordinates() {
    let src = r#"use std::text::parse::*
my scan () =
    parse::advance 1
    my saved = parse::snapshot()
    my first = parse::item()
    my at = parse::pos()
    parse::restore saved
    my again = parse::pos()
    parse::cut()
    my second = parse::item()
    (first.to_string, at, again, second.to_string, parse::eof())
case read_prefix "👩‍💻\r\n!" scan:
    result::ok p -> (p.value, p.rest)
    result::err _ -> (("", (0,0), (0,0), "", true), "")
"#;
    assert_eq!(
        run(src).0,
        [r#"(("\r\n", (2, 1), (1, 2), "\r\n", false), "!")"#]
    );
}

#[test]
fn parse_eof_and_explicit_failure_abort_without_resuming() {
    let src = r#"use std::text::parse::*
my reject () = parse::fail (str_error {line:7, column:8, unexpected:nil, expected:["word"], message:[]})
my report (f: () -> [parse] _) = case read_prefix "" f:
    result::ok _ -> (0,0)
    result::err e -> (e.line,e.column)
(report (\() -> parse::item()), report reject)
"#;
    assert_eq!(run(src).0, ["((1, 1), (7, 8))"]);
}

#[test]
fn parse_rejects_inconsistent_slots_even_in_unused_functions() {
    for body in [
        "(): [parse char] str = word()",
        "(): [parse str str_error (int,int) (str,int,int)] str = word()",
        "(): [parse char str_error (int,int) (str,int,bool)] str = word()",
        "(): str = parse::item()",
        "() = (parse::item()).text",
        "() = parse::restore (parse::pos())",
        "() = parse::restore (1,1,1)",
        "() = parse::fail true",
        r#"() = char {text:"ab",}"#,
    ] {
        let src = format!("use std::text::parse::*\nour bad{body}\n");
        assert!(compile(&src).is_err(), "{src}");
    }
}

#[test]
fn parser_arguments_test_the_payload_before_selecting_a_constructor_arm() {
    let src = r#"our get x = case x:
    just ~"GET :item" if item == "first" -> "guard"
    opt::just (~"GET :item") -> item
    just t -> "fallback=" + t
    nil -> "empty"
our post x = case x:
    just rule { "POST " item = word } -> item
    _ -> "miss"
say: get (just "GET first")
say: get (just "GET second")
say: get (just "GET second!")
say: get nil
say: post (if true: just "POST hi" else: nil)
say: post (just "POST hi!")
case result::ok "GET path":
    result::ok ~"GET :k" -> say k
    result::ok _ -> say "invalid"
    result::err _ -> say "err"
my ready = :ready "GET now"
case ready:
    :ready ~"GET :item" -> say item
    _ -> say "miss""#;
    assert_eq!(
        run(src).1,
        "guard\nsecond\nfallback=GET second!\nempty\nhi\nmiss\npath\nnow\n"
    );
}

#[test]
fn catch_value_and_operation_arms_try_the_next_pattern_on_a_prefix() {
    let src = r#"act task:
    our post: str -> str
my fetch arg = catch arg:
    just ~"GET :item" -> item
    just (rule { "POST " item = word }) -> item
    _ -> "miss"
my route path = catch task::post path:
    task::post ~"GET :name", k -> k name
    task::post _, _ -> "miss"
    x -> x
say: fetch (just "GET a")
say: fetch (just "POST b")
say: fetch (just "GET a!")
say: fetch nil
say: route "GET c"
say: route "GET c!""#;
    assert_eq!(run(src).1, "a\nb\nmiss\nmiss\nc\nmiss\n");
}

#[test]
fn nested_parser_arguments_are_refutable_and_constrain_their_bindings() {
    let incomplete = r#"case just "a": just ~"b" -> 1, nil -> 2"#;
    assert_eq!(
        compile(incomplete).err().unwrap().cause,
        Cause::NonExhaustiveCase
    );
    for src in [
        r#"our bad x = case x: just ~"GET :k" -> if k: 1 else: 2, _ -> 0"#,
        r#"case just 42: just ~"GET :k" -> k, _ -> """#,
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
    for src in [
        r#"my (a, ~"GET :k") = (1, "GET a")"#,
        r#"my just (~"GET :k") = just "GET a""#,
        r#"my unused (rule { "GET " k = word }) = k"#,
        r#"my unused = \(~"GET :k") -> k"#,
        r#"my f = \(~"GET :k") -> k
f "GET a""#,
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::RefutableParameter,
            "{src}"
        );
    }
}

#[test]
fn static_parser_values_pass_through_annotated_functions_and_keep_their_fields() {
    let src = r#"use std::text::parse::*
my assignment = rule { key = word "=" value = word }
my run (p:() -> [parse] _) s = read_prefix s p
case run assignment "name=alice;rest":
    result::ok r -> say (r.value.key, r.value.value, r.rest)
    result::err _ -> say "miss"
case run (~"GET :item") "GET users!":
    result::ok r -> say (r.value.item, r.rest)
    result::err _ -> say "miss"
case run assignment "name=!":
    result::ok _ -> say "unexpected"
    result::err e -> say (e.line, e.column, e.expected)
case run assignment "猫=卵;":
    result::ok r -> say (r.value.key, r.value.value, r.rest)
    result::err _ -> say "miss""#;
    assert_eq!(
        run(src).1,
        "(name, alice, ;rest)\n(users, !)\n(1, 6, [word])\n(猫, 卵, ;)\n"
    );
    // §5.4 still protects a parser supplied across an unannotated boundary.
    let no_permission = src.replace("(p:() -> [parse] _)", "p");
    assert!(matches!(
        compile(&no_permission).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
    let wrong = r#"use std::text::parse::*
our bad s = case read_prefix s (rule { name = word }):
    result::ok r -> if r.value.name: 1 else: 0
    result::err _ -> 0"#;
    assert!(compile(wrong).is_err());
}

#[test]
fn a_parser_call_uses_the_current_cursor_and_updates_the_handlers_coordinates() {
    let src = r#"use std::text::parse::*
my p = rule { key = word ":" value = word }
my both() =
    parse::advance 2
    my r = p()
    (r.key, r.value, parse::pos())
case read_prefix "a\nb:c;rest" both:
    result::ok r -> say (r.value, r.rest)
    result::err _ -> say "miss""#;
    assert_eq!(run(src).1, "((b, c, (2, 4)), ;rest)\n");
}

#[test]
fn named_results_win_and_positional_results_keep_source_order() {
    let src = r#"use std::text::parse::*
my size() = word().len
case read_prefix "a:b;" (rule { word ":" word }):
    result::ok r -> say (r.value, r.rest)
    result::err _ -> say "miss"
case read_prefix "abc:太郎!" (rule { size ":" word }):
    result::ok r -> say (r.value, r.rest)
    result::err _ -> say "miss"
case read_prefix "a:b!" (rule { word ":" v = word }):
    result::ok r -> say (r.value.v, r.rest)
    result::err _ -> say "miss"
case read_prefix "a:b!" (~"{word tail = ..}"):
    result::ok r -> say (r.value.tail, r.rest)
    result::err _ -> say "miss"
my p = rule { k = word }
case read_prefix "x!" (rule { p }):
    result::ok r -> say (r.value.k, r.rest)
    result::err _ -> say "miss"
case "ab": rule { word | "cd" } -> say "word", _ -> say "miss""#;
    assert_eq!(
        run(src).1,
        "((a, b), ;)\n((3, 太郎), !)\n(b, !)\n(:b!, )\n(x, !)\nword\n"
    );
}

#[test]
fn lazy_repetition_extends_only_as_far_as_the_suffix_needs() {
    let src = r#"use std::text::parse::*
my rest (p:() -> [parse] _) s = case read_prefix s p:
    result::ok r -> r.rest
    result::err _ -> "miss"
say: rest (rule { "a"*? "a" }) "aaa"
say: rest (rule { "a"+? "a" }) "aaa"
say: rest (rule { "a"* "a" }) "aaa"
say: rest (rule { "a"*? "ab" }) "aaab!"
say: rest (rule { "a"+? "ab" }) "ab!"
say: rest (rule { "a"*? "a"*? "b" }) "aabb"
case "aaa": rule { "a"*? "a" } -> say "all", _ -> say "miss"
case "ab": rule { "a"*? "a" | "ab" } -> say "wrong", _ -> say "committed"
case "ab": rule { "a"*? "x" | "ab" } -> say "right", _ -> say "miss"
case "abc": rule { ""*? "ab" } -> say "wrong", _ -> say "stopped"
case "ab": rule { ""+? "ab" } -> say "once", _ -> say "miss"
case "aa/a/猫": rule { "a"*? "/" "a"+? "/" tail = word } -> say tail, _ -> say "miss""#;
    assert_eq!(
        run(src).1,
        "aa\na\nmiss\n!\nmiss\nb\nall\ncommitted\nright\nstopped\nonce\n猫\n"
    );
}

#[test]
fn interior_rest_selects_the_shortest_whole_graphemes_before_the_suffix() {
    let src = r#"use std::text::parse::*
my cut s = case s:
    rule { left = .. ":" right = .. } -> (left,right)
    _ -> ("no","cut")
say: cut "a:b:c"
say: cut ":"
say: cut "no"
say: cut "👩‍🔬か\u{3099}:tail"
case "a:b:c":
    rule { a = .. ":" b = .. ":" c = .. } -> say (a,b,c)
    _ -> say "miss"
case "a:a:a":
    rule { x = .. ":" "a" } -> say x
    _ -> say "miss"
case read_prefix "a:a:a" (rule { x = .. ":" "a" }):
    result::ok r -> say (r.value.x,r.rest)
    result::err _ -> say "miss"
case "x\r\ny": rule { .. "\n" .. } -> say "split", _ -> say "crlf"
case "e\u{301}y": rule { .. "\u{301}" .. } -> say "split", _ -> say "cluster"
case "a/b/c": ~"{a = ..}/{b = ..}" -> say (a,b), _ -> say "miss""#;
    assert_eq!(
        run(src).1,
        "(a, b:c)\n(, )\n(no, cut)\n(👩‍🔬か\u{3099}, tail)\n(a, b, c)\na:a\n(a, :a)\ncrlf\ncluster\n(a, b/c)\n"
    );
}
