//! §3b.3–4 and §5.2. Defaults replace a subtree, never its siblings.
use super::*;

fn verify(src: &str, types: &[(&str, &str)], roots: &[&str]) {
    check(src, types);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        roots,
        "{src}"
    );
}

fn gap(src: &str) {
    let err = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap_or_else(|| panic!("accepted {src}"));
    assert_eq!(err.cause, Cause::NonExhaustiveCase, "{src}");
}

#[test]
fn a_miss_in_one_default_does_not_require_its_missing_field() {
    for form in ["case", "catch"] {
        let src = format!(
            "our f r = {form} r:
    {{child:{{flag:true}} = {{}}}} -> 1
    {{child:{{flag:false}} = {{flag:false,}}}} -> 2
f {{}}
f {{child:{{flag:true,}},}}
f {{child:{{flag:false,}},}}"
        );
        verify(
            &src,
            &[("f", "{child?: {flag: bool}} -> int")],
            &["2", "1", "2"],
        );
        gap(&format!(
            "our bad r = {form} r:
    {{child:{{flag:true}} = {{flag:false,}}}} -> 1
    {{child:{{flag:false}} = {{flag:true,}}}} -> 0"
        ));
        gap(&format!(
            "our bad r = {form} r:
    {{child:{{flag:true}} = {{flag:true,}}}} if true -> 1
    {{child:{{flag:true}}}} -> 2
    {{child:{{flag:false}}}} -> 3"
        ));
    }
}

#[test]
fn the_same_arm_must_cover_the_replacement_and_the_sibling() {
    for form in ["case", "catch"] {
        let src = format!(
            "our f r = {form} r:
    {{child:{{flag:true}}={{flag:true,}}, z:false}} -> 1
    {{child:{{flag:false}}={{flag:false,}}, z:true}} -> 0
    {{child:{{flag:false}}, z:false}} -> 3
    {{child:{{flag:true}}, z:true}} -> 2
f {{z:true,}}
f {{z:false,}}
f {{child:{{flag:true,}},z:true}}"
        );
        verify(
            &src,
            &[("f", "{child?: {flag: bool}, z: bool} -> int")],
            &["0", "1", "2"],
        );
        gap(&format!(
            "our bad r = {form} r:
    {{child:{{flag:true}} = {{flag:true,}}, z:true}} -> 1
    {{child:{{flag:false}}, z:true}} -> 2
    {{child:{{flag:_}}, z:false}} -> 3"
        ));
    }
}

#[test]
fn nested_defaults_keep_each_presence_test() {
    let src = "our f r = catch r:
    {child:{inner:{flag:true} = {flag:true,}} = {}} -> 1
    {child:{inner:{flag:false}}} -> 2
f {}
f {child:{},}
f {child:{inner:{flag:false,},},}";
    verify(
        src,
        &[("f", "{child?: {inner?: {flag: bool}}} -> int")],
        &["1", "1", "2"],
    );
    let src = "our f (r:{child?:{flag?:bool}}) = catch r:
    {child:{flag:true = true} = {flag:true,}} -> 1
    {child:{flag:false} = {flag:false,}} -> 0
f {}
f {child:{},}
f {child:{flag:false,},}";
    verify(
        src,
        &[("f", "{child?: {flag?: bool}} -> int")],
        &["1", "1", "0"],
    );
    gap("our f (r:{child?:{flag?:bool}}) = catch r:
    {child:{flag:true} = {flag:true,}} -> 1
    {child:{flag:false} = {flag:false,}} -> 0");
}

#[test]
fn tuple_columns_and_integer_ranges_use_the_same_replacement() {
    let src = "our f x = catch x:
    {child:({a:true}, 2) = ({a:true,}, 2)} -> 1
    {child:({a:true}, (..1 | 3..))} -> 2
    {child:({a:false}, _)} -> 0
f {}
f {child:({a:true,},4),}
f {child:({a:false,},2),}";
    verify(
        src,
        &[("f", "{child?: ({a: bool}, int)} -> int")],
        &["1", "2", "0"],
    );
    gap(&src.replace("}, 2)} -> 1", "}, 3)} -> 1"));
}

#[test]
fn the_leftmost_field_controls_a_default_with_a_spread() {
    let src = "our f r = case r:
    {child:{flag:true} = {..{flag:true,}, flag:false}} -> 1
    {child:{flag:false}} -> 0
f {}
f {child:{flag:false,},}";
    verify(src, &[("f", "{child?: {flag: bool}} -> int")], &["1", "0"]);
    gap(&src.replace("..{flag:true,}, flag:false", "flag:false, ..{flag:true,}"));
}

#[test]
fn a_suspended_sibling_preserves_the_known_test_and_conditional_row() {
    for form in ["case", "catch"] {
        let src = format!(
            "act q:
    our ask: () -> int
our pick r = {form} r:
    {{child:{{flag:true,n}} = {{flag:true,n:q::ask()}}}} -> n
    {{child:{{flag:false,n}}}} -> n
our some () = pick {{child:{{flag:false,n:7}},}}
our absent () = pick {{}}
some ()
catch absent (): q::ask(), k -> k 2 + k 3"
        );
        verify(
            &src,
            &[
                ("pick", "{child?: {flag: bool, n: 'a}} -> [q] ('a | int)"),
                ("some", "() -> int"),
                ("absent", "() -> [q] int"),
            ],
            &["7", "5"],
        );
    }
}

#[test]
fn resuming_a_failed_default_retries_the_next_arm_with_the_original_record() {
    let src = "act q:
    our ask: () -> int
our pick r = catch r:
    {child:{flag:true,n} = {flag:false,n:q::ask()}} -> n
    {child:{flag:false,n} = {flag:false,n:9}} -> n
catch (pick {}): q::ask(), k -> k 2 + k 3
catch (pick {child:{flag:true,n:7},}): q::ask(), k -> 4";
    verify(
        src,
        &[("pick", "{child?: {flag: bool, n: 'a}} -> [q] ('a | int)")],
        &["18", "7"],
    );
}

#[test]
fn two_separate_requests_do_not_prove_coverage() {
    gap("act q:
    our ask: () -> bool
our pick r = catch r:
    {child:{flag:true} = {flag:q::ask(),}} -> 1
    {child:{flag:false} = {flag:q::ask(),}} -> 0");
    let src = "act q:
    our ask: () -> bool
our pick r = catch r:
    {child:{flag:(true | false)} = {flag:q::ask(),}} -> 1
catch (pick {}): q::ask(), k -> k true + k false";
    verify(
        src,
        &[("pick", "{child?: {flag: bool}} -> [q] int")],
        &["2"],
    );
}

#[test]
fn the_only_arm_constrains_both_producers_of_a_required_field() {
    for form in ["case", "catch"] {
        let src = format!(
            "our f d r = {form} r: {{child:{{flag}} = d}} -> flag
f {{flag:3,}} {{}}
f {{flag:5,}} {{child:{{flag:7,}},}}"
        );
        verify(
            &src,
            &[("f", "{flag: 'a} -> {child?: {flag: 'b}} -> ('b | 'a)")],
            &["3", "7"],
        );
    }
}

#[test]
fn optional_children_only_become_required_when_the_arms_need_them() {
    let src = "our f r = catch r:
    {child:{flag:true,n} = {flag:true,n:4},z:_} -> n
    {z:true} -> 1
    {z:false} -> 2
f {child:{}, z:true}
f {child:{flag:true,n:6},z:false}";
    // Omitting z from the first arm makes it optional in all arms.
    gap(&src.replace(",z:_}", "}"));
    verify(
        src,
        &[(
            "f",
            "{child?: {flag?: bool, n?: 'a}, z: bool} -> ('a | int)",
        )],
        &["1", "6"],
    );
    let src = "our f (r:{child?:{flag:bool}}) = catch r:
    {child:{flag:(true | false)} = {flag:true,}} -> 1
f {}";
    verify(src, &[("f", "{child?: {flag: bool}} -> int")], &["1"]);
    gap("our f (r:{child?:{flag?:bool}}) = catch r:
    {child:{flag:(true | false)} = {flag:true,}} -> 1
f {child:{},}");
}

#[test]
fn an_unknown_spread_can_hide_the_value_but_not_the_presence() {
    let src = "our f x r = case r:
    {child:{flag:(true | false)} = {..x, flag:true}} -> 1
f {} {}
f {flag:false,} {}";
    verify(
        src,
        &[("f", "{flag?: bool, ..} -> {child?: {flag: bool}} -> int")],
        &["1", "1"],
    );
    gap("our f x r = case r:
    {child:{flag:true} = {..x, flag:true}} -> 1
    {child:{flag:false}} -> 2
f {} {}");
}

#[test]
fn operation_coverage_checks_the_packet_and_the_replacement_separately() {
    let src = "act q:
    our take: {child?:{flag:bool}} -> int
our f r = catch q::take r:
    q::take {child:{flag} = {flag:true,}}, k -> if flag: 1 else: 0
f {}
f {child:{flag:false,},}";
    verify(src, &[("f", "{child?: {flag: bool}} -> int")], &["1", "0"]);
    let src = "act q:
    our take: {child?:{flag:bool}} -> int
our f r = catch q::take r:
    q::take {child:{flag} = {}}, k -> if flag: 1 else: 0
catch (f {}): q::take _, k -> k 88
catch (f {child:{flag:false,},}): q::take _, k -> k 88";
    verify(
        src,
        &[("f", "{child?: {flag: bool}} -> [q] int")],
        &["88", "0"],
    );
    let src = "act q:
    our take: {child?:{flag?:bool}} -> int
our f r = catch q::take r:
    q::take {child:{flag} = {flag:true,}}, k -> if flag: 1 else: 0
catch (f {}): q::take _, k -> k 88
catch (f {child:{},}): q::take _, k -> k 88";
    verify(
        src,
        &[("f", "{child?: {flag?: bool}} -> [q] int")],
        &["1", "88"],
    );
    let src = "act q:
    our take: {child?:{flag?:bool}} -> int
our f r = catch q::take r:
    q::take {child:{flag=false} = {}}, k -> if flag: 1 else: 0
f {}
f {child:{},}
f {child:{flag:true,},}";
    verify(
        src,
        &[("f", "{child?: {flag?: bool}} -> int")],
        &["0", "0", "1"],
    );
}

#[test]
fn one_exhaustive_packet_pattern_can_discharge_its_key() {
    let src = "act q:
    our take: {child?:{flag:bool}} -> int
our f r = catch q::take r:
    q::take {child:{flag:(true | false)} = {flag:true,}}, k -> 1
f {}
f {child:{flag:false,},}";
    verify(src, &[("f", "{child?: {flag: bool}} -> int")], &["1", "1"]);
}

#[test]
fn one_integer_disjunction_only_handles_every_packet_without_a_gap() {
    let src = "act q:
    our take: {n:int} -> int
our f r = catch q::take r:
    q::take {n:(..0 | 1..)}, k -> 2
f {n:0,}
f {n:3,}";
    verify(src, &[("f", "{n: int} -> int")], &["2", "2"]);
    let src = "act q:
    our take: {n:int} -> int
our f r = catch q::take r:
    q::take {n:(..0 | 2..)}, k -> 2
catch (f {n:1,}): q::take _, k -> k 7
catch (f {n:2,}): q::take _, k -> k 7";
    verify(src, &[("f", "{n: int} -> [q] int")], &["7", "2"]);
}

#[test]
fn neither_a_guard_nor_two_partial_clauses_discharge_an_operation() {
    let src = "act q:
    our take: {child?:{flag:bool}} -> int
our f r = catch q::take r:
    q::take {child:{flag} = {flag:true,}}, k if flag -> 1
catch (f {}): q::take _, k -> k 88
catch (f {child:{flag:false,},}): q::take _, k -> k 88";
    verify(
        src,
        &[("f", "{child?: {flag: bool}} -> [q] int")],
        &["1", "88"],
    );
    let src = "act q:
    our take: {child?:{flag:bool}} -> int
our f r = catch q::take r:
    q::take {child:{flag:true} = {flag:false,}}, k -> 1
    q::take {child:{flag:false} = {flag:true,}}, k -> 2
catch (f {}): q::take _, k -> k 33
catch (f {child:{flag:true,},}): q::take _, k -> k 88";
    verify(
        src,
        &[("f", "{child?: {flag: bool}} -> [q] int")],
        &["33", "1"],
    );
}

#[test]
fn discharging_a_packet_keeps_its_default_effect_and_all_resumptions() {
    let src = "act q:
    our take: {child?:{flag:bool}} -> int
act log:
    our ask: () -> bool
our f r = catch q::take r:
    q::take {child:{flag} = {flag:log::ask(),}}, k -> if flag: 1 else: 0
catch (f {}): log::ask(), k -> k true + k false
catch (f {child:{flag:false,},}): log::ask(), k -> 88";
    verify(
        src,
        &[("f", "{child?: {flag: bool}} -> [log] int")],
        &["1", "0"],
    );
}

#[test]
fn a_mixed_handler_covers_normal_arms_collectively_and_resumes_raw() {
    let src = "act q:
    our take: {child?:{flag:bool}} -> int
our f b r = catch (if b: ({my y = q::take r; {result:{ok:true, n:y},}}) else: ({})):
    {result:{ok:true,n} = {ok:true,n:9}} -> n
    {result:{ok:false,n}} -> 0
    q::take {child:{flag} = {flag:true,}}, k -> if flag: 12 else: 3
f true {}
f true {child:{flag:false,},}
f false {}";
    verify(
        src,
        &[("f", "bool -> {child?: {flag: bool}} -> int")],
        &["12", "3", "9"],
    );
    let src = "act q:
    our take: {child?:{flag:bool}} -> int
our f r = catch ({my y = q::take r; {result:{ok:true,n:y},}}):
    {result:{ok:true,n}} -> n + 1
    {result:{ok:false,n}} -> 0
    q::take {child:{flag} = {flag:true,}}, k -> if flag: (k 12).result.n else: 3
f {}
f {child:{flag:false,},}";
    verify(
        src,
        &[("f", "{child?: {flag: bool}} -> [q] int")],
        &["12", "3"],
    );
}
