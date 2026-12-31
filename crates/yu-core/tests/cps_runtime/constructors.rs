//! Constructing a product, matching it and retaining its old value.
use super::*;

#[test]
fn a_failed_guard_keeps_all_fields_for_the_next_arm() {
    check(
        r#"enum packet = pair int int | triple int int int | miss
my read t = case t:
    packet::triple a b c if {say (a,b,c);false} -> a
    packet::triple a _ c -> a+c
    packet::pair a b -> b-a
    packet::miss -> 0
my partial = packet::triple 2
my old = partial 3 5
say: read old
say: read: partial 1 8
say: read: packet::pair 13 21
say: read old
say: read: packet::miss"#,
        "(2, 3, 5)\n7\n(2, 1, 8)\n10\n8\n(2, 3, 5)\n7\n0\n",
    );
}

#[test]
fn a_function_can_be_carried_by_a_generic_product() {
    check(
        r#"enum task 'a = defer int 'a
my apply t = case t:
    task::defer n f -> f n
my action d x = x+d
my original = task::defer 8 (action 3)
say: apply original
say: apply: task::defer 2 (action 7)
say: apply original"#,
        "11\n9\n11\n",
    );
}

#[test]
fn a_fixed_payload_still_widens_an_integer() {
    check(
        r#"enum pair = weighted float int | exact int int
my read p = case p:
    pair::weighted x _ -> x
    pair::exact a b -> 1.0*(a+b)
say: read: pair::weighted 7 5
say: read: pair::exact 3 4"#,
        "7.0\n7.0\n",
    );
}

#[test]
fn an_opened_label_still_yields_to_a_local_value() {
    check(
        r#"enum shade = blue | amber
use shade::*
my amber = 42
my number x = case x:
    blue -> 1
    shade::amber -> 2
say amber
say: number blue
say: number shade::amber"#,
        "42\n1\n2\n",
    );
}

#[test]
fn two_open_families_share_only_unambiguous_labels() {
    check(
        r#"enum left = unknown | weight int
enum right = unknown | plain str
use left::*
use right::*
my value x = case x:
    weight n -> n
    left::unknown -> 0
my right_text r = case r:
    plain t -> t
    right::unknown -> "?"
my maker = weight
say: value: maker 9
say: value left::unknown
say: right_text: plain "雪"
say: right_text right::unknown"#,
        "9\n0\n雪\n?\n",
    );
}

#[test]
fn an_opened_product_uses_the_same_fields_and_casts() {
    check(
        r#"enum pair = weighted float int | exact int int
use pair::*
my read p = case p:
    weighted x _ -> x
    exact a b -> 1.0*(a+b)
say: read: weighted 7 5
say: read: exact 3 4"#,
        "7.0\n7.0\n",
    );
}

#[test]
fn opened_recursive_nodes_do_not_need_a_script_fallback() {
    let opened = r#"enum tree = leaf int | branch tree tree
use tree::*
my weight t = case t:
    leaf n -> n
    branch a b -> weight a + weight b
say: weight (branch (leaf 3) (branch (leaf 4) (leaf 5)))"#;
    let (decl, body) = opened.split_once("\nuse tree::*").unwrap();
    let qualified = format!(
        "{}{}",
        decl,
        body.replace("leaf", "tree::leaf")
            .replace("branch", "tree::branch")
    );
    for source in [opened, &qualified] {
        check(source, "12\n");
    }
}

#[test]
fn wide_product_guards_leave_the_original_available_to_the_next_arm() {
    check(
        r#"enum sample derives Eq, Debug:
    row int int int int int int
my a = sample::row(1,2,3,4,5,6)
my read x = case x:
    sample::row(_,_,v,_,_,_) if {say v;false} -> 0
    sample::row(_,_,_,_,_,_) if {say 7;false} -> 1
    sample::row(p,_,_,_,_,q) -> p*10+q
say: read a
say: a == sample::row(1,2,3,4,5,6)
say: a == sample::row(1,2,3,4,5,7)
say: a.debug"#,
        "3\n7\n16\ntrue\nfalse\nsample::row 1 2 3 4 5 6\n",
    );
}
