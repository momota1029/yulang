//! §§4.2 and 6.1. A variable head denotes the same constructor at
//! different arguments; each fresh opening may choose another one.
use super::*;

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
