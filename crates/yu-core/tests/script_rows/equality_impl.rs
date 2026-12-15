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
