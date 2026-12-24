//! §4.2 and §4.5. All tags share the declaration's parameters. A
//! saturated field keeps its own occurrence across checking and display.
use super::*;

const WRAP: &str = "enum wrap 'f 'a = wrapped ('f 'a) | none\nuse wrap::*\n";

#[test]
fn opening_the_constructor_twice_does_not_share_the_first_application() {
    let src = r#"enum wrap 'f 'a = wrapped ('f 'a)
use wrap::*
pub unpack (x:wrap 'f 'a): 'f 'a =
    case x:
        wrapped xs -> xs
say: unpack (wrapped [3])
say: unpack (wrapped (just "x"))"#;
    assert_eq!(output(src), "[3]\njust \"x\"\n");
    check(src, &[("unpack", "wrap 'f 'a -> 'f 'a")]);
    reject(&src.replace("wrapped xs -> xs", "wrapped xs -> [1]"));
    reject(&format!(
        "{WRAP}my pair (x:wrap 'f 'a) (y:wrap 'f 'b) = (x,y)\nsay: pair (wrapped [1]) (wrapped (just true))"
    ));
}

#[test]
fn partial_fields_and_alternatives_check_the_full_prefix() {
    let src = format!(
        "{WRAP}{}",
        r#"struct pair 'a 'b {left:'a,right:'b}
pub p:wrap (pair str) int = wrapped (pair {left:"a",right:2})
case p:
    wrapped q -> say q.right
    none -> say 0"#
    );
    assert_eq!(output(&src), "2\n");
    check(&src, &[("p", "wrap (pair str) int")]);
    reject(&src.replace("pair str", "pair int"));
    reject(&src.replace("pair str", "pair"));
    reject(&src.replace("right:2", "right:true"));
    check(
        &format!("{WRAP}pub q:wrap list int = none"),
        &[("q", "wrap list int")],
    );
    for head in ["int", "(list int)", "result"] {
        assert!(matches!(
            reject(&format!("{WRAP}pub q:wrap {head} int = none")).cause,
            Cause::InconsistentKinds { .. }
        ));
    }
}

#[test]
fn enum_fields_constrain_heads_and_suffixes_separately() {
    let src = r#"enum duo 'f 'a 'b = both ('f 'a, 'f 'b)
use duo::*
my start = both [1]
my x = start ["hi"]
case x:
    both a b -> say (a,b)"#;
    assert_eq!(output(src), "([1], [hi])\n");
    reject(&src.replace("start [\"hi\"]", "start (just true)"));
    reject("enum both 'f 'a = pack ('f 'a,'f 'a)\nuse both::*\nsay: pack [1] [true]");
    reject("enum bad 'a = pack ('f 'a)");
    reject("enum bad 'f 'a = pack ('f 'a) | other 'f");
}

#[test]
fn public_signatures_keep_parameter_order_and_hide_saturated_slots() {
    check(
        "enum packet 'b 'f 'a = both ('f 'a, 'f 'b)\nuse packet::*\npub mk x y = both [y] [x]",
        &[("mk", "'a -> 'b -> packet 'a list 'b")],
    );
    check(
        &format!("{WRAP}pub one x = wrapped [x]\npub two x = wrapped (wrapped [x])"),
        &[
            ("one", "'a -> wrap list 'a"),
            ("two", "'a -> wrap (wrap list) 'a"),
        ],
    );
    check(
        "enum wrap 'f 'a = wrapped {value:'f 'a}\nuse wrap::*\npub x = wrapped {value:[1]}",
        &[("x", "wrap list int")],
    );
    check(
        "enum pair 'p 'a 'b = make ('p 'a 'b)\nuse pair::*\npub x:pair result int str = make (ok 12)",
        &[("x", "pair result int str")],
    );
}

#[test]
fn a_choice_can_have_an_applied_field_and_a_direct_parameter() {
    let src = r#"enum p 'f 'a = x ('f 'a) | y 'a
use p::*
my foo (a:p list int) =
    case a:
        x n -> n
        y n -> [n]
say: foo (x [1])
say: foo (y 2)"#;
    assert_eq!(output(src), "[1]\n[2]\n");
    reject(&src.replace("x [1]", "x (just 1)"));
    reject(&src.replace("y 2", "y true"));
}

#[test]
fn joining_two_packets_does_not_choose_the_last_witness() {
    let src = r#"enum packet 'f 'a = a ('f 'a) | b ('f 'a)
use packet::*
pub e = if true: a [1] else: b (just 1)"#;
    check(src, &[("e", "(packet list int | packet opt int)")]);
    check(&src.replace("(just 1)", "[2]"), &[("e", "packet list int")]);
    let mixed = r#"enum branch 'f 'a = left ('f 'a) | right ('f str)
use branch::*
my x:branch list int = if true: left [1] else: right ["a"]
say x"#;
    assert_eq!(output(mixed), "left [1]\n");
    assert_eq!(output(&mixed.replace("true", "false")), "right [\"a\"]\n");
    reject(&mixed.replace("[\"a\"]", "(just \"a\")"));
}

#[test]
fn partial_applications_keep_demands_on_a_parameter_already_supplied() {
    for (decl, arg) in [("'f 'a", "[true]"), ("'f 'a", "(just 1)"), ("'a", "true")] {
        let src = format!(
            "enum both 'f 'a = pack ('f 'a, {decl})\nuse both::*\nmy p = pack [1]\nsay: p {arg}"
        );
        assert_eq!(reject(&src).cause, Cause::InconsistentTypes);
        let forwarded = src
            .replace("p = pack [1]", "p x = pack x")
            .replace("say: p", "say: p [1]");
        assert_eq!(reject(&forwarded).cause, Cause::InconsistentTypes);
    }
}

#[test]
fn aliases_and_a_lift_member_can_return_an_applied_enum() {
    let src = r#"enum tag 'f 'a = wrapped ('f 'a)
use tag::*
role Lift 'f:
    our lift: 'a -> 'f 'a
impl Lift (tag list):
    our lift x = wrapped [x]
my one:tag list int = Lift::lift 1
say one"#;
    assert_eq!(output(src), "wrapped [1]\n");
    check(
        "enum pick 'f 'a = took ('f 'a)\nuse pick::*\ntype tagged 'a = pick list 'a\npub x:tagged int = took [2]",
        &[("x", "pick list int")],
    );
}

#[test]
fn forwarding_without_a_result_annotation_keeps_both_ends_of_a_type() {
    let src = r#"enum holder 'f 'a = folded ('f 'a)
use holder::*
pub put (xs:'f 'a) = folded xs
pub get (x:holder 'f int) =
    case x:
        folded xs -> xs
say: get (put [1])
say: get (put (just 2))"#;
    check(
        src,
        &[
            ("put", "'f 'a -> holder 'f 'a"),
            ("get", "holder 'f int -> 'f int"),
        ],
    );
    assert_eq!(output(src), "[1]\njust 2\n");
    reject(&src.replace("put [1]", "put [true]"));
    reject(&src.replace("say: get (put [1])", "my wrong:opt int = get (put [1])"));
}

#[test]
fn a_record_variant_uses_the_same_parameter_inside_and_outside_an_application() {
    let src = "enum pair 'f 'a = value {x:'f 'a, y:'a}\nuse pair::*\nsay: value {x:[1], y:2}";
    assert_eq!(output(src), "value {x: [1], y: 2}\n");
    reject(&src.replace("y:2", "y:true"));
}

#[test]
fn two_arguments_and_nested_applications_preserve_their_order() {
    let src = r#"enum pair 'p 'a 'b = twice ('p 'a 'b,'p 'b 'a)
use pair::*
my x:pair result int str = twice (ok 1) (ok "hi")
say x"#;
    assert_eq!(output(src), "twice(ok 1, ok \"hi\")\n");
    reject(&src.replace("ok \"hi\"", "ok 1"));
    let nested =
        "enum stuff 'f 'a = val ('f ('f 'a))\nuse stuff::*\nmy x:stuff list int = val [[1]]\nsay x";
    assert_eq!(output(nested), "val [[1]]\n");
    reject(&nested.replace("[[1]]", "[[true]]"));
}
