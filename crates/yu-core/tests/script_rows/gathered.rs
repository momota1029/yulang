//! The existing list Fold uses singleton plus append, including
//! when the callback returns another handle of the input family.
use super::*;

fn run(source: &str) -> String {
    let mut bytes = Vec::new();
    compile(source).run(&mut bytes, 1024).unwrap();
    String::from_utf8(bytes).unwrap()
}

#[test]
fn generic_child_maps_work_inside_a_recursive_step() {
    let src = r#"enum item 'a = num 'a | row (list (item 'a))
use item::*
our sum (t:item int):int =
    case t:
        num n -> n
        row xs ->
            my ys = xs.map: \x -> x
            (ys + ys).fold 0: \v x -> v + sum x
say: sum (row [num 1,row [num 3,num 7]])
say: sum (row [])"#;
    assert_eq!(run(src), "42\n0\n");
    let bad = src.replace("num 7", "num true");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn named_children_use_the_same_slice_rules() {
    let src = r#"struct node { n:int, sons:list node }
our sum (x:node):int =
    my ys = x.sons.map: \s -> s
    (ys + ys).fold x.n: \n y -> n + sum y
my a = node {n:1,sons:[]}
say: sum (node {n:2,sons:[a,a]})"#;
    assert_eq!(run(src), "6\n");
}

#[test]
fn reconstructing_the_parent_after_mapping_a_recursive_call() {
    let src = r#"enum item = num int | row (list item)
use item::*
my increase (v:item):item =
    case v:
        num n -> num (n+1)
        row xs -> row (xs.map increase)
our sum (t:item):int =
    case t:
        num n -> n
        row xs -> xs.fold 0: \v x -> v + sum x
say: sum (increase (row [num 1,row [num 3,num 7]]))"#;
    assert_eq!(run(src), "14\n");
}

#[test]
fn each_resumption_keeps_its_own_collected_prefix() {
    let src = r#"use std::data::json::*
use value::*
act pick:
    our choose: () -> bool
my run v =
    case v:
        array xs ->
            my ys = xs.map: \x ->
                if pick::choose (): x
                else: null
            say: stringify (array ys)
        _ -> ()
my both (run:[pick] _) =
    catch run:
        pick::choose (), k ->
            both: k true
            both: k false
        v -> v
case parse "[1,2]":
    result::ok root ->
        both: run root
        say: stringify root
    result::err why -> say why"#;
    assert_eq!(
        run(src),
        concat!(
            "ok \"[1,2]\"\nok \"[1,null]\"\n",
            "ok \"[null,2]\"\nok \"[null,null]\"\n",
            "ok \"[1,2]\"\n",
        )
    );
}

#[test]
fn empty_dynamic_input_never_opens_the_missing_child() {
    let src = r#"use std::data::json::*
use value::*
my run v =
    case v:
        array xs ->
            my ys = xs.map: \x ->
                say "used"
                x
            say: stringify (array ys)
            say: stringify v
        _ -> say "unexpected"
case parse "[]":
    result::ok root -> run root
    result::err why -> say why"#;
    assert_eq!(run(src), "ok \"[]\"\nok \"[]\"\n");
    let full = src.replace("parse \"[]\"", "parse \"[1,2]\"");
    assert_eq!(run(&full), "used\nused\nok \"[1,2]\"\nok \"[1,2]\"\n");
}

#[test]
fn slices_can_be_concatenated_and_reversed() {
    let src = r#"use std::data::json::*
use value::*
case parse "[0,1,2,3]":
    result::ok v -> case v:
        array [_,..mid,_] ->
            my twice = mid + mid
            my more = [null] + twice + [number "4.00"]
            my reversed = more.fold []: \out x -> [x] + out
            say: stringify (array reversed)
            say: stringify twice[1]
            say: stringify (array mid)
        _ -> say "bad"
    _ -> say "failed""#;
    assert_eq!(
        run(src),
        "ok \"[4.00,2,1,2,1,null]\"\nok \"2\"\nok \"[1,2]\"\n"
    );
}

#[test]
fn repeated_key_child_pairs_keep_their_order() {
    let src = r#"use std::data::json::*
use value::*
my run v =
    case v:
        object xs ->
            my ys = xs.map: \p -> p
            say: stringify (object ys)
        _ -> say "unexpected"
case parse "{\u{22}k\u{22}:true,\u{22}k\u{22}:2}":
    result::ok root -> run root
    result::err why -> say why"#;
    assert_eq!(run(src), "ok \"{\\\"k\\\":true,\\\"k\\\":2}\"\n");
}

#[test]
fn array_and_both_endpoints_belong_to_the_snapshot() {
    let growing = r#"use std::data::json::*
use value::*
my run v =
    case v:
        array xs ->
            my $work = xs
            my old = $work
            &work = $work + xs
            say: stringify (array old)
            say: stringify (array xs)
            say: stringify (array $work)
        _ -> say "unexpected"
case parse "[0,1,2]":
    result::ok root -> run root
    result::err why -> say why"#;
    let shrinking = r#"use std::data::json::*
use value::*
my run v =
    case v:
        array xs ->
            my mapped = xs.fold xs: \out x ->
                case out:
                    [_, ..tail] -> tail
                    [] -> out
            say: stringify (array mapped)
            say: stringify (array xs)
            say: stringify v
        _ -> say "unexpected"
case parse "[0,1,2]":
    result::ok root -> run root
    result::err why -> say why"#;
    assert_eq!(
        run(growing),
        "ok \"[0,1,2]\"\nok \"[0,1,2]\"\nok \"[0,1,2,0,1,2]\"\n"
    );
    assert_eq!(
        run(shrinking),
        "ok \"[]\"\nok \"[0,1,2]\"\nok \"[0,1,2]\"\n"
    );
}
