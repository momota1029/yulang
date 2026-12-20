//! §3b.3, §4.3. Only a present field has an initialized payload.
//! Check the open schemes before selecting any runtime path.
use super::*;

#[test]
fn a_second_join_does_not_read_the_absent_union() {
    let defs = r#"our make a b = if b: ({x:(if a: 1 else: "str"),}) else: ({})
our again a b c = if c: make a b else: ({x:false,})
our with_default r = {..r,x:2}
our test a b c = (with_default (again a b c)).x"#;
    check(
        defs,
        &[
            ("make", "bool -> bool -> {}"),
            ("again", "bool -> bool -> bool -> {}"),
            ("with_default", "{x?: 'a, ..} -> {x: ('a | int), ..}"),
            ("test", "bool -> bool -> bool -> int | str | bool"),
        ],
    );
    let src = format!(
        "{defs}
test true true true
test false true true
test true false true
test true false false"
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["1", "\"str\"", "2", "false"]
    );
    let bad = format!("{defs}\nour wrong a b = (make a b).x");
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn an_absent_parent_does_not_make_its_required_child_optional() {
    let defs = r#"our make a b = if b: ({child:{x:(if a: 1 else: "s"),},}) else: ({})
our read {child={x:9,}} = child.x
our both a b = read (make a b)
our match_child a b = case (make a b):
    {child:{x}} -> x
    {} -> 9"#;
    check(
        defs,
        &[
            ("make", "bool -> bool -> {}"),
            ("read", "{child?: {x: 'a}} -> ('a | int)"),
            ("both", "bool -> bool -> int | str"),
            ("match_child", "bool -> bool -> int | str"),
        ],
    );
    for f in ["both", "match_child"] {
        let src = format!("{defs}\n{f} true true\n{f} false true\n{f} false false");
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["1", "\"s\"", "9"]
        );
    }
}

#[test]
fn only_the_chosen_partial_application_captures_its_argument() {
    let defs = "our first n x = n
our other x = 2
our make n b = if b: ({run:(first n),}) else: ({})
our again a b = if a: make 10 b else: make 20 b
our read {run=other} x = run x
our both a b = read (again a b) 3";
    check(
        defs,
        &[
            ("first", "'a -> any -> 'a"),
            ("other", "any -> int"),
            ("make", "any -> bool -> {}"),
            ("again", "bool -> bool -> {}"),
            ("read", "{run?: 'a -> ['e] 'b} -> 'a -> ['e] ('b | int)"),
            ("both", "bool -> bool -> int"),
        ],
    );
    let src = format!("{defs}\nboth true true\nboth false true\nboth true false\nboth false false");
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["10", "20", "2", "2"]
    );
}

#[test]
fn supplied_and_local_callbacks_keep_distinct_handlers_through_a_join() {
    let src = "act ask:
    our get: () -> int
my fetch x = ask::get()
my inside(a: [ask] _) = catch a: ask::get(), k -> 1
my outside(a: [ask] _) = catch a: ask::get(), k -> 2
my with_run r = {..r,run:fetch}
our via r x = inside ((with_run r).run x)
our pick b = if b: ({run:fetch,}) else: ({})
our both b = via (pick b) 3
outside (both true)
outside (both false)";
    check(
        src,
        &[
            ("via", "{run?: 'a -> ['e] 'b, ..} -> 'a -> ['e] ('b | int)"),
            ("pick", "bool -> {}"),
            ("both", "bool -> [ask] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["2", "1"]);
}

#[test]
fn convert_and_freeze_only_present_packet_fields() {
    let defs = "act q:
    our take: {x?:int} -> int
our make a b = if b: ({x:(if a: 4 else: 9),}) else: ({})
our test a b = catch q::take (make a b):
    q::take {x=7}, k -> k x + k x";
    check(
        defs,
        &[
            ("make", "bool -> bool -> {}"),
            ("test", "bool -> bool -> [q] int"),
        ],
    );
    let src = format!(
        "{defs}
catch (test true true): q::take _, k -> 0
catch (test false true): q::take _, k -> 0
catch (test true false): q::take _, k -> 0"
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["8", "18", "14"]
    );
    let wrong = defs.replace("else: 9", "else: true");
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(wrong.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn an_absent_list_has_no_columns_to_copy() {
    let src = "our make b = if b: ({x:[(1, true), (2, false)],}) else: ({})
our again a b = if a: make b else: ({x:[(3, false)],})
our read {x=[]} = x
our both a b = read (again a b)
both true true
both true false
both false false";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[(1, true), (2, false)]", "[]", "[(3, false)]"]
    );
}

#[test]
fn a_constructor_lower_does_not_constrain_the_other_branch() {
    for body in [
        "if a: x else: if b: just true else: just 2",
        "if a: just true else: if b: just 2 else: x",
        "if a: just 2 else: if b: x else: just true",
    ] {
        check(
            &format!("pub choose a b x = {body}"),
            &[("choose", "bool -> bool -> 'a -> ('a | opt (int | bool))")],
        );
    }
    check(
        r#"pub pick a x = if a: just x else: x
pub nested b = pick b (just 1)
pub choose a x = if a: just 1 else: x
pub record b = choose b {x:1}
pub identity b = choose b (\x -> x)
pub elements b = choose b [true]"#,
        &[
            ("pick", "bool -> 'a -> ('a | opt 'a)"),
            ("nested", "bool -> opt (int | opt int)"),
            ("choose", "bool -> 'a -> ('a | opt int)"),
            ("record", "bool -> ({x: int} | opt int)"),
            ("identity", "bool -> (('a -> 'a) | opt int)"),
            ("elements", "bool -> (array bool | opt int)"),
        ],
    );
}

#[test]
fn callback_and_error_survive_projection_and_instantiation() {
    check(
        r#"pub chain r f = (if true: ok r else: err true).and_then f"#,
        &[(
            "chain",
            "'a -> ('a -> ['e] 'b) -> ['e] ('b | result never bool)",
        )],
    );
    let scheme = "result 'a 'b -> ('a -> ['e] 'c) -> ['e] ('c | result never 'b)";
    for body in [
        "std::data::result::and_then r f",
        "case r: result::ok value -> f value, result::err e -> result::err e",
    ] {
        check(
            &format!(
                r#"act query:
    our get: () -> int
pub chain r f = {body}
pub recover r = chain r (\_ -> err true)
pub ask r = chain r (\_ -> ok (query::get()))"#
            ),
            &[
                ("chain", scheme),
                ("recover", "result any 'a -> result never ('a | bool)"),
                ("ask", "result any 'a -> [query] result int 'a"),
            ],
        );
    }
}

#[test]
fn every_lower_is_checked_against_demands_and_local_scope() {
    for src in [
        "pub both b x = if b: x else: just 1\npub bad x: int = if true: both false x else: 1",
        "pub f b x = if b: just 1 else: x\npub bad b = case f b 3: just x -> x, nil -> 1",
        "act relay:\n    our echo: 'x -> 'x\nour h(a:[relay] _) = catch a: relay::echo x,k -> if true: just x else: 1",
    ] {
        let p = Prelude::standard().unwrap();
        for err in [
            p.compile_script(src.into()).err(),
            p.inspect_script(src.into()).err(),
        ] {
            assert_eq!(
                err.unwrap_or_else(|| panic!("{src}")).cause,
                Cause::InconsistentTypes,
                "{src}"
            );
        }
    }
}
