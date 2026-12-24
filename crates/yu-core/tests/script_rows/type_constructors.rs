//! §§4.2 and 6.1. A variable head denotes the same constructor at
//! different arguments; each fresh opening may choose another one.
use super::*;
#[path = "type_constructors/alternatives.rs"]
mod alternatives;

fn output(source: &str) -> String {
    let mut bytes = Vec::new();
    compile(source).run(&mut bytes, 512).unwrap();
    String::from_utf8(bytes).unwrap()
}

fn reject(source: &str) -> yu_core::effect::nominal::syntax::Diagnostic {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .err()
        .unwrap_or_else(|| panic!("accepted {source}"))
}

#[test]
fn higher_parameters_remain_visible_in_the_checked_interface() {
    check(
        "pub keep (x:'f 'a): 'f 'a = x",
        &[("keep", "'f 'a -> 'f 'a")],
    );
}

#[test]
fn identity_can_use_a_list_an_option_a_result_and_a_partially_applied_pair() {
    let source = r#"my keep (x:'f 'a): 'f 'a = x
struct pair 'a 'b {left:'a,right:'b}
say: keep [1]
say: keep (just true)
my a:result int str = ok 42
say: keep a
my p = keep (pair {left:"tag",right:42})
say p.left
say p.right"#;
    assert_eq!(output(source), "[1]\njust true\nok 42\ntag\n42\n");
}

#[test]
fn two_arguments_follow_the_order_in_each_application() {
    let source = r#"my pairwise (x:'p 'a 'b) (y:'p 'b 'a) = (x,y)
struct pair 'a 'b {left:'a,right:'b}
my (p,q) = pairwise (pair {left:1,right:"a"}) (pair {left:"b",right:2})
say p.left
say q.left"#;
    assert_eq!(output(source), "1\nb\n");
    reject(&source.replace("left:\"b\"", "left:true"));
    reject("my f (x:'p 'a 'b) = x\nsay: f [1]");
}

#[test]
fn constructor_fields_specialize_at_each_argument_in_declaration_order() {
    let source = r#"struct wrap 'f 'a {value:'f 'a}
struct pair 'a 'b {left:'a,right:'b}
my one:wrap list int = wrap {value:[1]}
my two:wrap (pair str) int = wrap {value:pair {left:"tag",right:1}}
say one.value
say two.value.left
struct both 'f 'a 'b {x:'f 'a, y:'f 'b}
my b:both list int str = both {x:[1],y:["hey"]}
say b.x
say b.y"#;
    assert_eq!(output(source), "[1]\ntag\n[1]\n[hey]\n");
    for bad in [
        source.replace("pair str", "pair int"),
        source.replace("wrap list int", "wrap list str"),
        source.replace("wrap list int", "wrap list"),
        source.replace("wrap list int", "wrap int int"),
        source.replace("y:[\"hey\"]", "y:just \"hey\""),
    ] {
        reject(&bad);
    }
}

#[test]
fn reject_inconsistent_prefixes_and_rigid_results_even_in_unused_bodies() {
    let src = r#"my match_heads (x:'f 'a) (y:'f 'b) = (x,y)
struct pair 'a 'b {left:'a,right:'b}
pub wrong () = match_heads (pair {left:1,right:2}) (pair {left:"tag",right:true})
say 7"#;
    reject(src);
    for source in [
        "my two (x:'f 'a) (y:'f 'b) = (x,y)\npub wrong () = two [1] (just true)\nsay 7",
        "my bad (x:'f 'a): 'f 'a = [1]\nsay 7",
        "my bad (x:'f 'a): 'f 'b = x\nsay 7",
        "my bad (x:'f 'a): 'a = x\nsay 7",
        "my two (x:'f 'a) (y:'f 'a) = (x,y)\nsay: two [1] [true]",
        "my two (x:'f int) (y:'f int) = (x,y)\nmy one = two [1]\nsay: one (just 1)",
        "struct wrap 'f 'a {value:'f 'a}\npub wrong () =\n    my w:wrap list int = wrap {value:[true]}\n    w\nsay 1",
    ] {
        reject(source);
    }
}

#[test]
fn finite_kinds_and_first_sites_are_checked_without_a_call() {
    for source in [
        "my bad (x:'f 'f) = 7\nsay 1",
        "my bad (x:'f) (y:'f int) = 7\nsay 1",
        "my bad (x:'f 'a) (y:['f] 'a) = x\nsay 1",
        "my bad (x:'f 'a) (y:'f int str) = x\nsay 1",
    ] {
        let diag = reject(source);
        let Cause::InconsistentKinds { first, .. } = diag.cause else {
            panic!("{diag:?}")
        };
        assert!(source[first].contains("'f"), "{source}");
        assert!(!source[diag.range].is_empty());
    }
}

#[test]
fn aliases_and_wrappers_preserve_constraints_before_specialization() {
    let src = r#"my two (x:'f 'a) (y:'f 'a) = x
my f x y = two x y
my skip () = f [1] [2]
say: skip ()"#;
    assert_eq!(output(src), "[1]\n");
    let unused = src.replace("say: skip ()", "say 7");
    for invalid in [
        unused.replace("[2]", "(just 1)"),
        unused.replace("[2]", "[true]"),
        unused.replace("f [1] [2]", "two [1] (just 2)"),
        unused
            .replace("my f x y = two x y", "my f = two")
            .replace("[2]", "(just 2)"),
        "my f (x:'f 'a) = x\nmy export x = f x\nmy skip () = export 1\nsay 7".into(),
        "my f (x:'f 'a): 'f 'a = x\nmy alias = f\nmy skip () = alias 1\nsay 7".into(),
        "my f (x:'f 'a): int = x\nsay 1".into(),
        "my f (x:'f 'a) = x.left\nsay 1".into(),
        "my f (x:'f 'a) (y:'a) = y\nmy skip () = f [1] true\nsay 7".into(),
    ] {
        reject(&invalid);
    }
    assert_eq!(
        output("my keep (x:'f 'a) = x\nmy nested y = keep y\nsay: nested [1]"),
        "[1]\n"
    );
    assert_eq!(
        output("my keep (x:'f 'a) = x\nenum other 'x = alone 'x\nsay: keep (other::alone 1)"),
        "alone 1\n"
    );
}

#[test]
fn type_aliases_expand_at_saturation_with_the_written_argument_order() {
    let source = r#"type nested 'x = seq (seq 'x)
type seq 'v = list 'v
type swapped 'e 'v = result 'v 'e
type tagged 'v = pair str 'v
type on 'f 'a = 'f 'a
struct pair 'x 'y {x:'x,y:'y}
my keep (x:seq 'a):seq 'a = x
my f (x:on 'f 'a): 'f 'a = x
my a:nested int = [[1],[2]]
my b:swapped str int = err "x"
my c:tagged int = pair {x:"s",y:42}
say: keep [true]
say: keep [1]
say a
say b
say c.y
say: f (just 3)
say: f [1]"#;
    assert_eq!(
        output(source),
        "[true]\n[1]\n[[1], [2]]\nerr \"x\"\n42\njust 3\n[1]\n"
    );
    for bad in [
        source.replace("= x\nmy f", "= [true]\nmy f"),
        source.replace("seq (seq 'x)", "seq (seq bool)"),
        source.replace("swapped str int", "swapped int str"),
        source.replace("tagged int", "tagged bool"),
        source.replace("on 'f 'a): 'f 'a", "on 'f 'a): 'f 'b"),
    ] {
        reject(&bad);
    }
}

#[test]
fn unused_aliases_have_checked_kinds_and_bounded_expansion() {
    for source in [
        "type seq 'a = list 'a\nmy bad:seq = [1]",
        "type seq 'a = list 'a\ntype missing = seq",
        "type seq 'a = list 'a\nstruct wrap 'f 'a {value:'f 'a}\nmy x:wrap seq int = wrap {value:[1]}",
        "type seq 'a = list 'a\nmy wrong (x:seq int) = x\npub dead () = wrong [true]",
        "type seq 'a = list 'a\nmy keep (x:seq 'a):seq 'a = [true]",
        "my keep (x:list 'a):list 'a = [true]",
        "my keep (x:opt 'a):opt 'a = just 1",
        "type nested 'f 'a = 'f 'a\nmy x:nested int int = 7",
        "type a 'x = b 'x\ntype b 'y = a 'y",
        "type a 'x = list 'y",
        "type a 'x = no_such 'x",
        "type a 'x = list",
        "type a 'x = list 'x 'x",
        "type a 'x = 'x 'x",
        "type a 'x 'x = int",
        "type first 'a 'b = 'a\nmy bad:first int list = 5",
    ] {
        reject(&format!("{source}\nsay 7"));
    }
    let mut growing = String::from("type a0 'x = ('x,'x)\n");
    for i in 0..20 {
        growing.push_str(&format!("type a{} 'x = (a{i} 'x,a{i} 'x)\n", i + 1));
    }
    growing.push_str("say 7");
    reject(&growing);
}

#[test]
fn applied_alias_in_an_impl_has_the_same_key_as_its_expansion() {
    let src = r#"type tag 'v = pair str 'v
struct pair 'a 'b {left:'a,right:'b}
role New 'r:
    our make: int -> 'r
impl New (tag int):
    our make x = pair {left:"yes",right:x}
my x:pair str int = New::make 42
say x.right"#;
    assert_eq!(output(src), "42\n");
    assert_eq!(output(&src.replace("x:pair str int", "x:tag int")), "42\n");
    reject(&src.replace("x:pair str int", "x:tag str"));
}

#[test]
fn aliases_share_the_leaf_with_data_fields_and_other_constructor_arguments() {
    let src = r#"type seq 'a = list 'a
struct bag 'b {data:seq 'b}
my got:bag int = bag {data:[1]}
say got.data"#;
    assert_eq!(output(src), "[1]\n");
    reject(&src.replace("[1]", "[true]"));

    let src = r#"type foo 'a = list 'a
my g (x:'f 'a) (y:foo 'a): 'f 'a = x
my skip () = g (just 1) [2]
say 1"#;
    assert_eq!(output(src), "1\n");
    reject(&src.replace("[2]", "[false]"));
}
