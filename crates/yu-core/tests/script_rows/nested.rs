//! §3b.3, §5.1–5.2. A required field of an optional record is
//! required whenever the record exists. The converse is independent.
use super::*;

#[test]
fn outer_absence_is_a_miss() {
    let src = "act q:
    our take: {child?: {x: int}} -> int
our pick r = catch q::take r:
    q::take {child:{x}}, k -> x
    q::take _, k -> 9
pick {}
pick {child:{x:3,},}";
    let (definition, _) = src.split_once("\npick ").unwrap();
    check(definition, &[("pick", "{child?: {x: int}} -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["9", "3"]);
}

#[test]
fn inner_absence_enables_the_default() {
    let src = "act q:
    our take: {child: {x?: int}} -> int
our pick r = catch q::take r:
    q::take {child:{x=17}}, k -> x
pick {child:{},}
pick {child:{x:3,},}";
    let (definition, _) = src.split_once("\npick ").unwrap();
    check(definition, &[("pick", "{child: {x?: int}} -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["17", "3"]);
}

#[test]
fn outer_default_supplies_a_required_child() {
    let src = "act q:
    our take: {child?: {x: int}} -> int
our pick r = catch q::take r:
    q::take {child={x:7,}}, k -> child.x
pick {}
pick {child:{x:3,},}";
    let (definition, _) = src.split_once("\npick ").unwrap();
    check(definition, &[("pick", "{child?: {x: int}} -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["7", "3"]);
}

#[test]
fn an_optional_tuple_has_one_presence_bit() {
    let src = "act q:
    our take: {child?: (bool, int)} -> int
our pick r = catch q::take r:
    q::take {child:(true,n)}, k -> n
    q::take _, k -> 9
pick {}
pick {child:(true,3),}";
    let (definition, _) = src.split_once("\npick ").unwrap();
    check(definition, &[("pick", "{child?: (bool, int)} -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["9", "3"]);
}

#[test]
fn a_missing_parent_skips_the_effectful_default() {
    let src = "act q:
    our take: {child?: {x?: int}} -> int
act ask:
    our get: () -> int
our pick b = catch (if b: q::take {child:{},} else: q::take {}):
    q::take {child:{x=ask::get()}}, k -> x
    q::take _, k -> 31
catch (pick false): ask::get(), k -> 0
catch (pick true): ask::get(), k -> k 2 + k 4";
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("pick", "bool -> [ask] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["31", "6"]);
}

#[test]
fn forwarding_keeps_the_nested_argument_and_original_continuation() {
    let src = "act q:
    our take: {child?: {x:int}} -> int
our pick r = catch q::take r:
    q::take {child:{x}}, k -> x
catch (pick {}): q::take _, k -> k 31
catch (pick {child:{x:3,},}): q::take _, k -> 0";
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("pick", "{child?: {x: int}} -> [q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["31", "3"]);
}

#[test]
fn annotated_value_matches_share_the_record_shape() {
    let src = "our f (r:{child?:{x:int}}) = case r:
    {child:{x}} -> x
    _ -> 99
f {}
f {child:{x:4,},}";
    let (definition, _) = src.split_once("\nf ").unwrap();
    check(
        definition,
        &[("f", "{child?: {x: ('a & int)}} -> ('a | int)")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["99", "4"]);
}

#[test]
fn tuple_packets_can_contain_optional_records() {
    let src = "act q:
    our take: ({child?:{x:int}},bool) -> int
our f r = catch q::take r:
    q::take ({child:{x}},true), k -> x
    q::take _, k -> 7
f ({},true)
f ({child:{x:23,},},true)";
    let (definition, _) = src.split_once("\nf ").unwrap();
    check(definition, &[("f", "({child?: {x: int}}, bool) -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["7", "23"]);
}

#[test]
fn unused_senders_and_arms_respect_inner_constraints() {
    let prelude = Prelude::standard().unwrap();
    for body in [
        "our bad () = q::take {child:{},}",
        "our bad () = q::take {child:{x:true,},}",
        "our bad r = catch q::take r: q::take {child:{x=true}}, k -> 1",
        "our bad r = catch q::take r: q::take {child:{x:true}}, k -> 1",
        "our bad r = catch q::take r: q::take {child:c}, k -> c.y",
        "our bad r = catch q::take r: q::take {child=1}, k -> child.x",
    ] {
        let src = format!("act q:\n    our take: {{child?: {{x: int}}}} -> int\n{body}");
        let err = prelude
            .compile_script(src.as_str().into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}
