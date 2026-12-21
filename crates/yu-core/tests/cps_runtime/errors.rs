//! §5.7, §8. An error is a typed request only in computation position.
use super::*;

#[test]
fn a_multishot_outer_handler_sees_both_wrap_routes() {
    let nested = include_str!("../../../../examples/playground/error-wrap.yu");
    for src in [nested.to_owned(), nested.replace("app_err::up: ", "")] {
        let report = check(&src, "file(not_found \"missing\")\n[42]\n");
        assert_eq!(report.resumes, 2);
    }
}

#[test]
fn callbacks_still_require_a_grant_across_wrap() {
    let outer = check(
        r##"error path_err:
    not_found str
    denied str
my f g = path_err::wrap: g()
say: path_err::wrap: f (\() -> path_err::denied "protected")"##,
        "err(denied \"protected\")\n",
    );
    let inner = check(
        r##"error path_err:
    not_found str
    denied str
my f (g: () -> [path_err] str) = path_err::wrap: g()
say: f (\() -> path_err::denied "protected")"##,
        "err(denied \"protected\")\n",
    );
    assert_eq!(outer.requests, 1);
    assert_eq!(inner.requests, 1);
}

#[test]
fn bound_error_values_are_built_before_throw() {
    check(
        r##"error path_err:
    not_found str
    denied str
my e:path_err=path_err::denied "A"
say e.show
my res: result int path_err=path_err::wrap: {say 1; e.throw; say 3; 42}
say res"##,
        "denied \"A\"\n1\nerr(denied \"A\")\n",
    );
}

#[test]
fn fail_projects_the_selected_constructor_and_err_may_be_a_binder() {
    check(
        r##"error path_err:
    not_found str
    denied str
error app_err:
    path from path_err
    other int
my read path = case path: "/ok" -> "data", _ -> fail path_err::not_found path
my res:result str app_err=app_err::wrap: read "/missing"
say: case res: ok text -> text, err err -> "error: " + err.show
my e:path_err=path_err::denied "A"
say: path_err::wrap: fail e
say: path_err::wrap: fail (path_err::denied "A")"##,
        "error: path(not_found \"/missing\")\nerr(denied \"A\")\nerr(denied \"A\")\n",
    );
}

#[test]
fn a_row_cast_raises_only_the_linked_family() {
    check(
        r##"error path_err:
    not_found str
    denied str
error app_err:
    path from path_err
    other int
my read_path(path:str): [path_err] str = fail (path_err::denied path)
my read_as_app(path:str): [app_err] str = read_path path
say: catch (read_as_app "x"): app_err::path e, _ -> e.show"##,
        "denied \"x\"\n",
    );
}

#[test]
fn the_same_tag_denotes_a_value_or_a_request_by_context() {
    check(
        r##"error issue 'a:
    empty
    item 'a
    name str
our keep x =
    my e=issue::item x
    e
my unit_value = issue::empty
my value = (issue::name "x")
say: (unit_value.show, value.show, (keep 42).show, (issue::wrap: issue::empty), (issue::wrap: fail issue::empty))"##,
        "(empty, name \"x\", item 42, err empty, err empty)\n",
    );
}

#[test]
fn up_sends_the_inner_value_to_the_outer_named_arm() {
    check(
        r##"error path_err:
    not_found str
    denied str
error app_err:
    path from path_err
    other int
say: catch (app_err::up (path_err::denied "no")):
    app_err::path e, _ -> e.show"##,
        "denied \"no\"\n",
    );
}

#[test]
fn a_normal_return_can_cross_an_up_handler() {
    check(
        r##"error path_err:
    not_found str
    denied str
error app_err:
    path from path_err
    other int
say: app_err::wrap: app_err::up: 42"##,
        "ok 42\n",
    );
}

#[test]
fn empty_arms_case_payloads_and_explicit_throw() {
    check(
        r##"error issue:
    empty
    item int
my e=issue::item 42
say: issue::wrap: fail e
say: issue::wrap: issue::empty
say: issue::wrap: issue::empty.throw
say: case e: issue::empty -> 0, issue::item n -> n"##,
        "err(item 42)\nerr empty\nerr empty\n42\n",
    );
}

#[test]
fn error_requests_obey_their_numeric_annotation() {
    check(
        r##"error problem:
    item float
say: problem::wrap: problem::item 3"##,
        "err(item 3.0)\n",
    );
}

#[test]
fn the_two_shapes_of_product_payloads() {
    check(
        r##"error issue:
    pair int str
    item {code:int, text:str}
say: issue::wrap: issue::pair (3,"a")
say: issue::wrap: issue::item {code:2,text:"b"}"##,
        "err(pair 3 \"a\")\nerr(item {code: 2, text: \"b\"})\n",
    );
}

#[test]
fn a_helper_can_itself_be_passed_by_value() {
    check(
        r##"error problem:
    bad int
my action = problem::wrap
say: action: problem::bad 3"##,
        "err(bad 3)\n",
    );
}

#[test]
fn named_payloads_use_declaration_order() {
    check(
        r##"error issue:
    item {z:int, a:str}
say: issue::wrap: issue::item {a:"b", z:4}"##,
        "err(item {z: 4, a: \"b\"})\n",
    );
}

#[test]
fn tuple_payloads_are_one_argument_even_as_values() {
    check(
        r##"error issue:
    pair float str
my x=issue::pair (2,"ok")
say x"##,
        "pair 2.0 \"ok\"\n",
    );
}

#[test]
fn error_value_patterns_unpack_a_single_tuple() {
    check(
        r##"error issue:
    pair int str
my x=issue::pair (2,"ok")
say: case x: issue::pair (n,s) -> (s,n)"##,
        "(ok, 2)\n",
    );
}

#[test]
fn nested_enum_equality_invokes_a_written_member() {
    check(
        r##"struct note {v:int}
impl Eq note:
    our x.eq y = true
enum choice derives Eq:
    some note
    none
say: choice::some (note {v:1}) == choice::some (note {v:2})"##,
        "true\n",
    );
}

#[test]
fn named_enum_fields_keep_their_order_in_both_modes() {
    check(
        r##"enum choice derives Eq, Debug:
    named {z:int,a:str}
my x=choice::named {z:2,a:"ok"}
say: x.debug
say x
say: x == x"##,
        "choice::named {z: 2, a: \"ok\"}\nnamed {z: 2, a: \"ok\"}\ntrue\n",
    );
}

#[test]
fn abort_does_not_enter_the_error_or_normal_arm() {
    for (body, message) in [
        (r#"builtin::abort "boom""#, "boom"),
        ("[1][2]", "index 2 out of bounds for length 1"),
    ] {
        let source = format!("error issue:\n    bad int\nissue::wrap: {body}\nsay 5");
        let (_, program) = Prelude::standard()
            .unwrap()
            .compile_cps_at(source.into(), None)
            .unwrap();
        assert_eq!(program.run(32), Err(RuntimeError::Abort(message.into())));
    }
}

#[test]
fn derived_operations_take_the_declared_fields_and_requests_take_a_single_payload() {
    check(
        r#"error failure derives Debug:
    tuple float str
say: (failure::tuple 4 "five").debug
my a = failure::tuple (4,"six")
say: a.debug
say: failure::wrap: failure::tuple (5,"x")"#,
        "failure::tuple 4.0 \"five\"\nfailure::tuple 4.0 \"six\"\nerr(tuple 5.0 \"x\")\n",
    );
    check(
        r#"error failure derives Eq:
    tuple int str
say: (failure::tuple 4 "a") == (failure::tuple 4 "a")
say: (failure::tuple 4 "a") == (failure::tuple 4 "b")"#,
        "true\nfalse\n",
    );
}
