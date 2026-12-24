//! The same type, recipes and constructor projections must be used by
//! parsed values, ordinary code, and recursive functions in another scope.
use super::*;

fn show(source: &str) -> String {
    use yu_core::effect::nominal::syntax::script::Host;
    let mut output = Vec::new();
    compile(source)
        .run_with_host(&mut output, 1024, Host::Preview)
        .unwrap();
    String::from_utf8(output).unwrap()
}

#[test]
fn public_interfaces_are_closed_before_the_first_call() {
    check(
        r#"use std::data::json::*
pub decode src = parse src
pub encode v = stringify v"#,
        &[
            ("decode", "str -> result (value) str"),
            ("encode", "value -> result str str"),
        ],
    );
}

#[test]
fn a_parser_result_can_be_traversed_and_reencoded() {
    let source = r#"use std::data::json::*
use value::*
my count x =
    case x:
        null -> 0
        boolean b -> 1
        string t -> 1
        number raw -> 1
        array xs -> xs.fold 0: \n v -> n + count v
        object members -> members.fold 0: \n p -> n + count p.1
case parse "{\u{22}🍁\u{22}:1.00,\u{22}🍁\u{22}:[null,true,-0,1e+0003]}":
    result::ok v ->
        say: count v
        case stringify v:
            result::ok text -> say text
            result::err e -> say e
    result::err e -> say e"#;
    assert_eq!(
        show(source),
        "4\n{\"🍁\":1.00,\"🍁\":[null,true,-0,1e+0003]}\n"
    );
}

#[test]
fn serialization_observes_both_ends_of_a_slice() {
    let source = r#"use std::data::json::*
use value::*
my copy t =
    case t:
        object pairs ->
            case pairs:
                [_,..middle,_] -> object middle
                _ -> object []
        _ -> t
case parse "{\u{22}a\u{22}:1,\u{22}b\u{22}:2,\u{22}c\u{22}:3}":
    result::ok t -> say: stringify (copy t)
    result::err why -> say why"#;
    assert_eq!(show(source), "ok \"{\\\"b\\\":2}\"\n");
}

#[test]
fn the_caller_can_construct_a_recursive_value_under_an_alias() {
    let source = r#"enum value = local int
use std::data::json::value as tree
use tree::*
our build (n:int):tree =
    if n == 0: null
    else: object [("k",build (n - 1))]
my a:std::data::json::value = build 2
case std::data::json::stringify (array [a,boolean false,object []]):
    result::ok text -> say text
    result::err e -> say e"#;
    assert_eq!(show(source), "[{\"k\":{\"k\":null}},false,{}]\n");
    let qualified = r#"use std::data::json::value::*
say: std::data::json::stringify (number "1E-4000")"#;
    assert_eq!(show(qualified), "ok \"1E-4000\"\n");
}

#[test]
fn failures_have_a_reason_and_are_ordinary_results() {
    let source = r#"use std::data::json::*
case parse "[1,]":
    result::ok v -> say false
    result::err msg -> say: msg.len > 0
case stringify (value::number "01"):
    result::ok text -> say false
    result::err msg -> say: msg.len > 0
say: stringify (value::boolean true)"#;
    assert_eq!(show(source), "true\ntrue\nok \"true\"\n");
}

#[test]
fn only_the_declared_type_and_module_can_use_the_recipes() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "use std::data::json::*\nmy unused a = stringify 7\nsay 1",
        "use std::data::json::*\nuse value::*\nmy v = object [(3,null)]\nsay 1",
        r#"use std::data::json::*
use value::*
my v = object [("k",true)]
say 1"#,
        r#"use std::data::json::*
enum value = null
say: stringify value::null"#,
        "use std::data::json::value\nenum value = null\nsay 1",
        r#"use std::data::json::*
say: builtin::json_parse "null""#,
        r#"use std::data::json::*
say: builtin::json_stringify value::null"#,
    ] {
        assert!(lib.compile_script(source.into()).is_err(), "{source}");
    }
}

#[test]
fn module_imports_keep_the_type_and_constructor_names_lexical() {
    let source = r#"mod first:
    use std::data::json::*
    pub a = value::number "-1"
mod second:
    use std::data::json::value as j
    use j::*
    pub b = j::object [("x",first::a),("x",null)]
mod third:
    use std::data::json::value::*
    pub c = string "ok"
my xs:list (std::data::json::value) = [second::b,third::c]
case std::data::json::stringify (std::data::json::value::array xs):
    result::ok text -> say text
    result::err why -> say why"#;
    assert_eq!(show(source), "[{\"x\":-1,\"x\":null},\"ok\"]\n");
    let sibling = "mod first:\n    use std::data::json::value::*\n    pub a = null\nmod other:\n    pub b = null\nsay 1";
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(sibling.into())
            .is_err()
    );
}

#[test]
fn selecting_constructors_does_not_turn_nested_tests_into_bindings() {
    let src = r#"use std::data::json::*
use value::*
my classify source =
    case parse source:
        result::ok null -> 0
        result::ok (array [_,..rest]) -> 1 + builtin::length rest
        result::ok (array []) -> -1
        _ -> -2
say: classify "null"
say: classify "true"
say: classify "[]"
say: classify "[1,2]"
say: classify "[""#;
    let expected = "0\n-2\n-1\n2\n-2\n";
    assert_eq!(show(src), expected);
    let qualified = src
        .replace("ok null", "ok value::null")
        .replace("array ", "value::array ");
    assert_eq!(show(&qualified), expected);
    let guarded = src.replace("ok null -> 0", "ok null if false -> 0");
    assert_eq!(show(&guarded), "-2\n-2\n-1\n2\n-2\n");
}
