//! §4b.1, §6.5. A stored row retains the declared constructor owner
//! through append, option tags and writes in another statement root.
use super::*;

const DECLARATIONS: &str = "enum B=red int | blue
enum C=red int | blue
type A=opt (opt B)";

fn reject(body: &str) {
    let src = format!("{DECLARATIONS}\n{body}");
    let error = compile(&src).err().expect(&src);
    assert!(
        matches!(
            error.cause,
            Cause::InconsistentTypes
                | Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
        ),
        "{src}: {error:?}"
    );
}

#[test]
fn an_empty_sequence_has_no_tag_to_convert() {
    let src = format!(
        "{DECLARATIONS}
my f x=[]
my v=f 0
my a:list B=v
my b:list B=v
(a,b)"
    );
    assert_eq!(run(&src).0, ["([], [])"]);
    reject("my f x=[]\nmy v=f 0\nmy a:list B=v\nmy b:list C=v\n(a,b)");
    reject("my v:list B=[]\nv+[C::blue]");
    reject("my v:list (opt B)=[nil]\nmy w:list (opt C)=v\nw");
}

#[test]
fn a_function_reuses_the_stored_row_and_evaluates_each_side_once() {
    let src = r#"enum B=red int | blue
my f (xs:list B) = xs+[B::red {say "more"; 2}]
my v:list B=[B::red {say "first"; 1}]
[..f v,B::blue]"#;
    let (values, printed) = run(src);
    assert_eq!(values, ["[B::red 1, B::red 2, B::blue]"]);
    assert_eq!(printed, "first\nmore\n");
}

#[test]
fn writes_through_captures_keep_the_owner_even_before_the_first_payload() {
    let src = format!(
        "{DECLARATIONS}
my $v:array A=[nil,just nil]
my change x =
    &v[1]=just (just (B::red x))
    ()
my before = $v
my _=change 5
(before,$v)"
    );
    assert_eq!(
        run(&src).0,
        ["([opt::nil, opt::just opt::nil], [opt::nil, opt::just opt::just(B::red 5)])"]
    );
    reject(
        "my $v:array A=[nil,just nil]
my change x =
    &v[1]=just (just (C::red x))
    ()
$v",
    );
    reject("my $v:array B=[B::blue]\nfor i in 1..<4: &v[0]=C::red i\n$v");
}

#[test]
fn indexing_writes_the_current_packet_without_mutating_a_snapshot() {
    let src = format!(
        "{DECLARATIONS}
my $v:array B=[B::blue]
my before = $v
for i in 1..<4: &v[0]=B::red i
($v,before)"
    );
    assert_eq!(run(&src).0, ["()", "([B::red 3], [B::blue])"]);
}

#[test]
fn mapped_constructors_can_be_selected_by_a_pattern_or_a_callback() {
    let src = format!(
        r#"{DECLARATIONS}
my xs:list int=[1,2,3]
my v:list B=xs.map: \i -> if i==2: B::blue else: B::red i
my read b = case b:
    B::red n -> n
    B::blue -> 0
my first = case v:
    [B::red n,.._] -> n
    _ -> 0
(v,v.map read,read v[1],read v[0],first,v.fold 0 (\s b->s+read b))"#
    );
    assert_eq!(
        run(&src).0,
        ["([B::red 1, B::blue, B::red 3], [1, 0, 3], 0, 1, 1, 4)"]
    );
}

#[test]
fn each_instantiation_retains_the_payload_and_its_owner() {
    let src = r#"enum Pair 'a=hit 'a|miss
my f xs=xs.map (\x->Pair::hit x)
my a:list (Pair int)=f []
my b:list (Pair int)=f [2,3]
my c:list (Pair bool)=f [false,true]
(a,b,c)"#;
    assert_eq!(
        run(src).0,
        ["([], [Pair::hit 2, Pair::hit 3], [Pair::hit false, Pair::hit true])"]
    );
    for seq in ["[]", "[1,2]", "(1..<3)"] {
        reject(&format!(
            r#"my a:list B={seq}.map (\i -> C::red i)
a"#
        ));
        reject(&format!(
            r#"my a:list B={seq}.map (\i -> B::red i)
my b:list C=a
b"#
        ));
        reject(&format!(
            r#"enum Pair 'a=hit 'a|miss
my a:list (Pair int)={seq}.map (\i -> Pair::hit true)
a"#
        ));
    }
}

#[test]
fn nested_options_and_payload_tuples_keep_their_tag_order() {
    let src = r#"enum Pair=hit int int|miss
type T=opt (opt Pair)
my build i=if i==1: nil elsif i==2: just nil elsif i==3: just (just Pair::miss) else: just (just (Pair::hit i (i+1)))
my v:list T=[1,2,3,4].map build
my read i=case v[i]:
    nil -> 10
    just nil -> 20
    just (just Pair::miss) -> 30
    just (just (Pair::hit n m)) -> n+m
(read 0,read 1,read 2,read 3)"#;
    assert_eq!(run(src).0, ["(10, 20, 30, 9)"]);
}

#[test]
fn constructor_rows_learn_the_first_loop_write_without_losing_a_snapshot() {
    for ty in ["", ":array B", ":list B"] {
        let src = format!(
            r#"{DECLARATIONS}
my build i=if i==2: B::blue else: B::red i
my read b=case b: B::red n->n, B::blue->0
my f xs=
    my $v{ty}=[]
    for i in xs: &v=[.. $v,build i]
    my old = $v
    &v[0]=B::blue
    (old.map read,$v.map read)
f [1,2,3]"#
        );
        assert_eq!(run(&src).0, ["([1, 0, 3], [0, 0, 3])"]);
    }
    reject(
        r#"my $v:array B=[]
for i in [1,2]: &v = $v+[B::red i]
$v"#,
    );
    reject(
        r#"my $v:array B=[]
for i in [1,2]: &v=[.. $v,C::red i]
$v"#,
    );
}

#[test]
fn stored_rows_read_before_any_constructor_has_been_written() {
    for ty in ["", ":array B"] {
        let src = format!(
            r#"{DECLARATIONS}
my $v{ty}=[]
for i in [1,2,3]:
    my n=case $v: [B::red x,.._]->x, _->0
    &v=[.. $v,B::red (i+n)]
$v"#
        );
        assert_eq!(run(&src).0, ["()", "[B::red 1, B::red 3, B::red 4]"]);
    }
    let src = format!(
        r#"{DECLARATIONS}
my $v=[]
for i in [1,2,3]:
    if i==2: &v=[.. $v]
    else: &v=[.. $v,B::red i]
$v"#
    );
    assert_eq!(run(&src).0, ["()", "[B::red 1, B::red 3]"]);
}

#[test]
fn stored_rows_append_runs_and_replace_a_nonempty_seed() {
    let src = format!(
        r#"{DECLARATIONS}
my build i=if i==2: B::blue else: B::red i
my $v=[]
my $w=[build 1,build 1,build 1]
for i in [1,2,3]:
    &v=[.. $v, .. [i].map build]
    &w[i-1]=build i
($v,$w)"#
    );
    assert_eq!(
        run(&src).0,
        [
            "()",
            "([B::red 1, B::blue, B::red 3], [B::red 1, B::blue, B::red 3])"
        ]
    );
}

#[test]
fn a_copy_of_an_initial_constructor_can_observe_later_writers() {
    for ty in ["", ":array B", ":list B", ":list any"] {
        let src = format!(
            r#"{DECLARATIONS}
my $p{ty}=[B::red 7]
my $q{ty}=[B::blue]
my $r{ty}=[B::blue]
for i in 1..<4:
    my old = $r
    &r[0]=$q[0]
    &q[0]=$p[0]
    &p[0]=if i==1: B::blue else: B::red i
($p,$q,$r)"#
        );
        assert_eq!(run(&src).0, ["()", "([B::red 3], [B::red 2], [B::blue])"]);
    }
}

#[test]
fn a_declared_read_supplies_its_owner_before_the_function_is_called() {
    let lib = Prelude::standard().unwrap();
    for (ty, value, pat, inferred) in [
        ("B", "x", "B::red n", "B"),
        ("list B", "x[0]", "B::red n", "list (B)"),
        ("(B,int)", "x.0", "B::red n", "(B, int)"),
        ("{b:B}", "x.b", "B::red n", "{b: B}"),
        ("(opt B,int)", "x.0", "just (B::red n)", "(opt (B), int)"),
        (
            "list A",
            "x[0]",
            "just (just (B::red n))",
            "list (opt (opt (B)))",
        ),
    ] {
        let body = format!("pub read (x:{ty}) = case {value}: {pat} -> n, _ -> 0\n1");
        let src = format!("{DECLARATIONS}\n{body}");
        let (_, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(
            types,
            [("read".into(), Some(format!("{inferred} -> int")))],
            "{src}"
        );
        reject(&body.replace("B::red", "C::red"));
    }
}

#[test]
fn a_captured_array_keeps_constructor_demands_distinct_from_writes() {
    for (name, ty, seed) in [
        ("v", ":list (opt B)", "[]"),
        ("v", ":array (opt B)", "[nil]"),
        ("$v", ":list (opt B)", "[just (B::red 7)]"),
        ("$v", "", "[just (B::red 7)]"),
    ] {
        let body = format!(
            "my {name}{ty}={seed}\nmy read i = case {name}[i]: just (B::red n) -> n, _ -> 0\n1"
        );
        assert_eq!(run(&format!("{DECLARATIONS}\n{body}")).0, ["1"]);
        reject(&body.replace("B::red n", "C::red n"));
    }
}

#[test]
fn a_record_argument_checks_the_owner_and_type_arguments_of_its_field() {
    let src = r#"enum Item 'a=hit 'a|miss
my read (v:{b:Item int})=case v.b: Item::hit n -> n, _ -> 0
read {b:Item::hit 7,}"#;
    assert_eq!(run(src).0, ["7"]);
    let bad = src.replace("Item::hit 7", r#"Item::hit "bad""#);
    assert!(compile(&bad).is_err());
}
