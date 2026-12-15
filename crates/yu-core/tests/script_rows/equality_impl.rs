//! §6.2–3. Derived equality and a written implementation have the same
//! prerequisites. A closed premise must be resolved in the whole module.
use super::*;

#[test]
fn impl_premises_follow_the_comparisons_that_the_member_actually_makes() {
    for member in [
        "derives Eq",
        "\nimpl Eq (point 't):\n    our x.eq y = x.value == y.value",
        "\nimpl Eq (point 't):\n    our x.eq y = x.value.eq y.value",
        "\nimpl Eq (point 't) where 't: Eq:\n    our x.eq y = x.value == y.value",
    ] {
        let src = format!(
            "struct point 'a {{value:'a}} {member}
our same(x:point 'a,y:point 'a) = x.eq y
same (point {{value:1}}) (point {{value:2}})
same (point {{value:true}}) (point {{value:true}})"
        );
        check(
            &src,
            &[("same", "point 'a -> point 'a -> bool where 'a: Eq")],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["false", "true"]
        );
    }
    let src = "struct point 'a {value:'a}
impl Eq (point 't):
    our x.eq y = true
our same(x:point 'a,y:point 'a) = x == y";
    check(src, &[("same", "point any -> point any -> bool")]);
    let explicit = src.replace(" 't):", " 't) where Eq('t):");
    check(
        &explicit,
        &[("same", "point 'a -> point 'a -> bool where 'a: Eq")],
    );
    let invalid = format!(
        r#"{explicit}
same (point {{value:["a"]}}) (point {{value:["a"]}})"#
    );
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(invalid.into())
            .is_err()
    );
}

#[test]
fn a_concrete_field_can_use_a_later_impl() {
    let decl = "struct point {value:list str} derives Eq";
    let implementation = "impl Eq (list str):\n    our x.eq y = x[0] == y[0]";
    for header in [
        format!("{decl}\n{implementation}"),
        format!("{implementation}\n{decl}"),
    ] {
        let src = format!(
            r#"{header}
point {{value:["a"]}} == point {{value:["b"]}}
point {{value:["a"]}} == point {{value:["a","b"]}}
(["a"]+["b"]) == (["a"]+["c"])
[1] == [2]"#
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 512).unwrap(),
            ["false", "true", "true", "false"]
        );
    }
    let src = "struct note {v:int}
struct box {n:note} derives Eq
impl Eq note:
    our x.eq y = x.v == y.v
box {n:note {v:3}} == box {n:note {v:3}}";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["true"]);
}

#[test]
fn a_missing_closed_instance_is_a_declaration_error() {
    let lib = Prelude::standard().unwrap();
    for (suffix, token) in [("", "Eq"), (" via value", "value")] {
        let src = format!("struct point {{value:list str}} derives Eq{suffix}");
        let err = lib.compile_script(src.clone().into()).err().unwrap();
        assert_eq!(&src[err.range], token);
        assert_eq!(
            err.cause,
            Cause::UnsatisfiedDerive {
                role: "Eq".into(),
                owner: "point".into(),
                field: "value".into()
            }
        );
    }
    for src in [
        "impl Eq (list str):\n    our x.eq y = 1",
        "struct point 'a {value:'a}\nimpl Eq (point 't):\n    our x.eq y = x.value",
        "act ask:\n    our get: () -> bool\nstruct point {value:int}\nimpl Eq point:\n    our x.eq y = ask::get()",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn derived_members_use_the_declared_product_of_each_alternative() {
    let src = r#"struct unit_box {} derives Eq, Debug
struct point(int,int) derives Eq
enum choice derives Eq, Debug:
    absent
    pair int str
    named {z: int, a: str}
error failure derives Eq, Debug:
    absent
    bad int
our same x = point(x,2) == point(1,2)
our describe x = (choice::pair x "hi").debug
our matches x = failure::bad x == failure::bad 1
(unit_box == unit_box, same 2, describe 1, matches 1,
 choice::absent == choice::pair 1 "hi",
 choice::pair 1 "x" == choice::pair 1 "y",
 (choice::named {a:"ok",z:2}).debug, (failure::bad 2).debug)"#;
    check(
        src,
        &[
            ("same", "int -> bool"),
            ("describe", "int -> str"),
            ("matches", "int -> bool"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [
            r#"(true, false, "choice::pair 1 \"hi\"", true, false, false, "choice::named {z: 2, a: \"ok\"}", "failure::bad 2")"#
        ]
    );
}

#[test]
fn derived_debug_delegates_to_the_selected_field_and_preserves_an_open_demand() {
    let src = r#"struct secret {key:str, ignored:int} derives Debug via key
our render x = x.debug
render (secret {ignored:5,key:"yes"})"#;
    check(src, &[("render", "'a -> str where 'a: Debug")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#""\"yes\"""#]
    );
    for invalid in [
        "enum choice derives Eq:\n    item int\nchoice::item false == choice::item 1",
        "enum choice derives Eq:\n    item int\nuse choice::*\nitem false == item false",
        "error failure derives Eq:\n    bad int\nfailure::bad 1 2 == failure::bad 1",
        "enum choice derives Eq:\n    item (list str)",
        "struct bad {x: int} derives Debug via missing",
        "enum choice derives Debug:\n    item int\nchoice::item 1 == choice::item 1",
    ] {
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(invalid.into())
                .is_err(),
            "{invalid}"
        );
    }
}

#[test]
fn derived_equality_survives_a_join_and_stored_error_values() {
    let src = r#"enum outcome derives Eq:
    yes int
    no int
error failure derives Eq:
    bad int
our choose x = if x: outcome::yes 1 else: outcome::no 1
my a = failure::bad 2
my b = failure::bad 2
(choose true == choose false, choose true == choose true, a == b)"#;
    check(src, &[("choose", "bool -> outcome")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(false, true, true)"]
    );
}
