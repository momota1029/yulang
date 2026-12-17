//! §6.3. A selected head has to supply all its premises before its
//! associated results are available, including for a constant method.
use super::*;

#[path = "prerequisites/division.rs"]
mod division;
#[path = "prerequisites/inferred.rs"]
mod inferred;
#[path = "prerequisites/inputs.rs"]
mod inputs;
#[path = "prerequisites/observations.rs"]
mod observations;
#[path = "prerequisites/receivers.rs"]
mod receivers;
#[path = "prerequisites/representations.rs"]
mod representations;
#[path = "prerequisites/rows.rs"]
mod rows;
#[path = "prerequisites/stored_slots.rs"]
mod stored_slots;

const PICKS: &str = "act ask:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct inner {x:int} with:
    impl Pick int:
        type value=int
        type effects=[ask]
        our p.pick i=ask::get() + p.x + i
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int where 'a: Pick(int,value='v,effects='e):
    type value='v
    type effects='e
    our p.pick i=p.x.pick i";
const POLY: &str = "our at c i=c.pick i
our wrap x=at (wrapper {x:x}) 1";
const BASIC: &str = "role Pick 'c 'k:
    type value
    our c.pick: 'k -> value
struct inner {x:int} with:
    impl Pick int:
        type value=int
        our p.pick i=p.x+i
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int where Pick('a,int,value=int):
    type value=int
    our p.pick i=p.x.pick i";

fn reject(source: String) -> Cause {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .err()
        .expect("expected dictionary check to fail")
        .cause
}

#[test]
fn nested_evidence_is_instantiated_at_each_use_and_both_shots_restore_the_result() {
    let source = format!(
        "{PICKS}
struct text {{x:str}} with:
    impl Pick int:
        type value=str
        type effects=[]
        our p.pick i=p.x
{POLY}
our run n=wrap (wrapper {{x:inner {{x:n}}}})
our msg s=wrap (text {{x:s}})
(msg \"ok\", (catch run 7: ask::get(), k -> k 4 + k 5))"
    );
    check(
        &source,
        &[
            (
                "at",
                "'a -> 'b -> ['e] 'c where 'a: Pick('b, value = 'c, effects = 'e)",
            ),
            (
                "wrap",
                "'a -> ['e] 'b where Pick(wrapper 'a, int, value = 'b, effects = 'e)",
            ),
            ("run", "int -> [ask] int"),
            ("msg", "str -> str"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 32).unwrap(),
        ["(\"ok\", 25)"]
    );
}

#[test]
fn a_forwarded_dictionary_row_still_crosses_callback_boundaries() {
    for (argument, expected) in [("f", "14"), ("(f: _ -> [ask] _)", "25")] {
        let source = format!(
            "{PICKS}
{POLY}
my inner_handler {argument}=catch f(): ask::get(), k -> k 4 + k 5
my action ()=wrap (inner {{x:7}})
catch inner_handler action: ask::get(), k -> k 6"
        );
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 32).unwrap(),
            [expected]
        );
    }
}

#[test]
fn attached_and_standalone_preambles_supply_the_same_abstract_input() {
    let (before, _) = PICKS.split_once("struct wrapper").unwrap();
    for head in [
        "struct wrapper 'a {x:'a} with:
    impl Pick int:
        where Pick('a,int,value='v,effects='e)
        type value='v
        type effects='e
        our p.pick i=p.x.pick i",
        "struct wrapper 'a {x:'a}
impl Pick (wrapper 'b) int:
    where 'b: Pick(int, effects='e, value='v)
    type value='v
    type effects='e
    our p.pick i=p.x.pick i",
    ] {
        let source = format!(
            "{before}{head}
{POLY}
catch wrap (inner {{x:7}}): ask::get(), k -> k 4"
        );
        assert_eq!(compile(&source).run(&mut Vec::new(), 32).unwrap(), ["12"]);
    }
}

const BOTH: &str = "act a:
    our get: () -> int
act b:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct left {v:int} with:
    impl Pick int:
        type value=int
        type effects=[a]
        our x.pick k=x.v + a::get()
struct right {v:int} with:
    impl Pick int:
        type value=int
        type effects=[b]
        our x.pick k=x.v + b::get()
struct duo 'a 'b {one:'a,two:'b}
impl Pick (duo 'p 'q) int where Pick('p,int,value=int,effects='e), 'q: Pick(int,value=int,effects='f):
    type value=int
    type effects='f
    our x.pick k=x.two.pick k
our read n=(duo {one:left {v:0},two:right {v:n}}).pick 1
catch read 7: b::get(), k -> k 9";

fn shared_value() -> String {
    BOTH.replace("value=int,effects=", "value='v,effects=")
        .replace(
            "type value=int\n    type effects='f",
            "type value='v\n    type effects='f",
        )
}

#[test]
fn sibling_answers_agree_without_transferring_capture_permissions() {
    let first = "Pick('p,int,value='v,effects='e), 'q: Pick(int,value='v,effects='f)";
    let shared = shared_value();
    for constraints in [
        first,
        "'q: Pick(int,value='v,effects='f), Pick('p,int,value='v,effects='e)",
        "'p: Pick(int,value='u,effects='e), 'q: Pick(int,value='v,effects='f), 'q: Pick(int,value='u), 'p: Pick(int,value=int)",
    ] {
        let src = shared.replace(first, constraints);
        check(&src, &[("read", "int -> [b] int")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 32).unwrap(), ["16"]);
        // The first dictionary's method is never invoked.
        let wrong = src
            .replacen("type value=int", "type value=str", 1)
            .replace("x.v + a::get()", r#" "bad""#);
        assert_eq!(reject(wrong), Cause::InconsistentTypes);
        assert_eq!(
            reject(src.replace("type effects='f", "type effects='e")),
            Cause::InconsistentTypes
        );
    }
}

const PROJECTED: &str = r#"role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct box 'a {v:'a} with:
    impl Pick int:
        type value='a
        type effects=[]
        our x.pick k=x.v
struct tag 'a {value:'a}
struct duo 'a 'b {one:'a,two:'b}
impl Pick (duo 'p 'q) int where Pick('p,int,value='v,effects='e), 'q: Pick(int,value='v,effects='f):
    type value='v
    type effects='f
    our x.pick k=x.two.pick k
our read (n:int)=(duo {one:box {v:tag {value:0}},two:box {v:tag {value:n}}}).pick 1
(read 7).value"#;

#[test]
fn a_shared_answer_carries_parameters_even_when_the_result_has_no_impl() {
    let src = PROJECTED;
    check(src, &[("read", "int -> tag int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 32).unwrap(), ["7"]);
    assert_eq!(
        reject(src.replace("value:0", "value:true")),
        Cause::InconsistentTypes
    );
    let other = src.replace("tag {value:0}", "box {v:0}");
    assert_eq!(reject(other), Cause::InconsistentTypes);
}

#[test]
fn repeated_parameter_fields_are_converted_before_testing_the_sibling_equation() {
    let head = PROJECTED
        .split_once("our read")
        .unwrap()
        .0
        .replace("one:'a,two:", "one:'a,other:'a,two:")
        .replace("x.two.pick", "x.one.pick")
        .replace("type effects='f", "type effects='e");
    let value = "(duo {one:box {v:1},other:box {v:2.5},two:box {v:n}}).pick 1";
    for header in [
        head.clone(),
        head.replace("one:'a,other:'a", "other:'a,one:'a"),
    ] {
        let src = format!("{header}our read (n:float)={value}\nread 7.0");
        check(&src, &[("read", "float -> float")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 32).unwrap(), ["1.0"]);
        let closed = format!("{header}{}", value.replace("v:n", "v:7"));
        assert_eq!(reject(closed.clone()), Cause::InconsistentTypes);
        assert_eq!(
            reject(closed.replace("v:2.5", "v:true")),
            Cause::InconsistentTypes
        );
        let rat = closed.replace("v:2.5", "v:1 / 2").replace("v:7", "v:7 / 3");
        assert_eq!(compile(&rat).run(&mut Vec::new(), 32).unwrap(), ["1/1"]);
    }
}

#[test]
fn every_child_is_required_but_only_the_selected_slot_flows_to_the_caller() {
    let source = BOTH;
    check(source, &[("read", "int -> [b] int")]);
    assert_eq!(compile(source).run(&mut Vec::new(), 32).unwrap(), ["16"]);
    assert_eq!(
        reject(source.replace("type effects='f", "type effects='e")),
        Cause::InconsistentTypes
    );
    assert!(matches!(
        reject(source.replace("one:left {v:0}", "one:0")),
        Cause::Unknown(_) | Cause::InconsistentTypes
    ));
}

#[test]
fn method_check_uses_rigid_value_and_row_even_in_an_unused_implementation() {
    let pure = PICKS.replace("type effects='e", "type effects=[]");
    compile(&pure);
    assert_eq!(
        reject(format!("{pure}\n(wrapper {{x:inner {{x:1}}}}).pick 1")),
        Cause::InconsistentTypes
    );
    for wrong in [
        PICKS.replace("p.x.pick i", "i"),
        PICKS.replace("'a: Pick(int", "'a: Pick(bool"),
        BASIC.replace("Pick('a,int,value=int)", "Pick((wrapper 'a),int,value=int)"),
    ] {
        assert_eq!(reject(wrong), Cause::InconsistentTypes);
    }
}

#[test]
fn a_constant_body_cannot_hide_a_missing_ambiguous_or_inconsistent_premise() {
    let constant = BASIC.replace("p.x.pick i", "42");
    let call = "(wrapper {x:inner {x:7}}).pick 1";
    let wrong = constant.replace("value=int):", "value=bool):");
    assert_eq!(reject(format!("{wrong}\n{call}")), Cause::InconsistentTypes);
    assert!(matches!(
        reject(format!("{constant}\n(wrapper {{x:7}}).pick 1")),
        Cause::Unknown(_)
    ));
    let duplicate = constant.replace(
        "struct wrapper",
        "    impl Pick int:
        type value=int
        our p.pick i=3
struct wrapper",
    );
    assert!(matches!(
        reject(format!("{duplicate}\n{call}")),
        Cause::Ambiguous(_)
    ));
    assert_eq!(
        compile(&format!("{constant}\n{call}"))
            .run(&mut Vec::new(), 16)
            .unwrap(),
        ["42"]
    );
}

#[test]
fn delegation_through_the_same_impl_descends_without_inline_expansion() {
    use std::fmt::Write as _;
    let mut source = format!("{BASIC}\nmy cell0=inner {{x:7}}");
    for i in 1..=96 {
        write!(source, "\nmy cell{i}=wrapper {{x:cell{}}}", i - 1).unwrap();
    }
    source.push_str("\ncell96.pick 1");
    assert_eq!(compile(&source).run(&mut Vec::new(), 16).unwrap(), ["8"]);
}

#[test]
fn constraints_on_the_same_unnamed_inputs_share_one_dictionary() {
    for split in [
        "'a: Pick(int,value='v), Pick('a,int,effects='e)",
        "Pick('a,int,effects='e), 'a: Pick(int,value='v)",
    ] {
        let prefix = PICKS.replace("'a: Pick(int,value='v,effects='e)", split);
        let source = format!(
            "{prefix}
{POLY}
catch wrap (inner {{x:7}}): ask::get(), k -> k 4 + k 5"
        );
        assert_eq!(compile(&source).run(&mut Vec::new(), 32).unwrap(), ["25"]);
    }
}

#[test]
fn repeated_fields_cannot_choose_different_evidence_for_one_parameter() {
    let mixed = BOTH
        .replace("duo 'a 'b {one:'a,two:'b}", "duo 'a {one:'a,two:'a}")
        .replace(
            "(duo 'p 'q) int where Pick('p,int,value=int,effects='e),",
            "(duo 'q) int where",
        );
    assert_eq!(reject(mixed.clone()), Cause::InconsistentTypes);
    assert_eq!(
        reject(mixed.replace("one:'a,two:'a", "two:'a,one:'a")),
        Cause::InconsistentTypes
    );
    let common = mixed.replace("one:left", "one:right");
    assert_eq!(compile(&common).run(&mut Vec::new(), 32).unwrap(), ["16"]);
}

#[test]
fn descending_to_a_smaller_dictionary_is_not_a_jump_to_the_enclosing_method() {
    let prefix = BASIC.replace("p.x.pick i", "p.x.pick i + 1");
    let source = format!("{prefix}\n(wrapper {{x:wrapper {{x:inner {{x:7}}}}}}).pick 1");
    assert_eq!(compile(&source).run(&mut Vec::new(), 32).unwrap(), ["10"]);
}

#[test]
fn a_premise_can_project_from_another_role() {
    let (base, _) = PICKS.split_once("struct wrapper").unwrap();
    let source = format!(
        "{base}role Get 'c 'k:
    type answer
    type acts
    our c.other: 'k -> [acts] answer
struct wrapper 'a {{x:'a}}
impl Get (wrapper 'a) int where 'a: Pick(int,value='v,effects='e):
    type answer='v
    type acts='e
    our p.other i=p.x.pick i
our test x=(wrapper {{x:inner {{x:x}}}}).other 1
catch test 7: ask::get(), k -> k 2"
    );
    check(&source, &[("test", "int -> [ask] int")]);
    assert_eq!(compile(&source).run(&mut Vec::new(), 32).unwrap(), ["10"]);
}
