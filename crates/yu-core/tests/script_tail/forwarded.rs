//! MutualReturns.productive. The first definition has no constructor
//! or literal at its own return site. Its caller needs the entire layout.
use super::*;

#[test]
fn a_forwarded_parameter_is_specialized_at_each_entry() {
    let src = r#"my p i v = q i v
my q i v = if i == 0: v else: p (i-1) v
(p 3 (1,2), p 3 4, p 3 "z", p 3 [7])"#;
    assert_eq!(roots(src), [r#"((1, 2), 4, "z", [7])"#]);
    assert_eq!(
        roots("my p (i,j)=q (i,j)\nmy q (i,j)=if i==0: (i,j) else: p (i-1,j+1)\np (3,4)"),
        ["(0, 7)"]
    );
    assert_eq!(
        roots("my p()=q()\nmy q()=if true: (1,2) else: p()\np()"),
        ["(1, 2)"]
    );
}

#[test]
fn each_callback_result_occupies_its_own_fields() {
    let src = r#"my p i f = q i f
my q i f = if i == 0: (f 1, f 2) else: p (i-1) f
p 3 (\i -> (i,i+1))"#;
    assert_eq!(roots(src), ["((1, 2), (2, 3))"]);
}

#[test]
fn a_case_beyond_two_forwarders_preserves_the_whole_payload() {
    let src = r#"enum C = ok ((int,int)) | bad
my p i = q i
my q i = r i
my r i = case i: 0 -> C::ok (3,4), _ -> p (i-1)
case p 3: C::ok (x,y) -> x+y, _ -> 0"#;
    assert_eq!(roots(src), ["7"]);
    let src = r#"enum A 'a = yes 'a | no
my p i v = q i v
my q i v = if i == 0: v else: p (i-1) v
p 2 (A::yes (1,2))"#;
    assert_eq!(roots(src), ["A::yes (1, 2)"]);
}

#[test]
fn nominal_arguments_keep_their_parameters_under_tags_and_sequences() {
    for (body, use_result, expected) in [
        (
            "just (v,1)",
            "case result: just (r,k) -> r.n.1+k, _ -> 0",
            "3",
        ),
        ("[just v]", "case result[0]: just r -> r.n.1, _ -> 0", "2"),
    ] {
        let src = format!(
            r#"struct R 'a {{n:'a}}
my p i v = q i v
my q i v = if i == 0: {body} else: p (i-1) v
my result = p 3 (R {{n:(1,2)}})
{use_result}"#
        );
        assert_eq!(roots(&src), [expected]);
    }
}

#[test]
fn the_result_still_checks_arity_and_nominal_identity() {
    let lib = Prelude::standard().unwrap();
    for (body, ty, cause) in [
        ("(3,4)", "(int,int,int)", Cause::Arity),
        ("H {n:7}", "K", Cause::InconsistentTypes),
    ] {
        let src = format!(
            "struct H {{n:int}}\nstruct K {{n:int}}\nmy p i=q i\nmy q i=if i==0: {body} else: p (i-1)\nmy v:{ty}=p 3\nv"
        );
        assert_eq!(lib.compile_script(src.into()).err().unwrap().cause, cause);
    }
}
