#![cfg(feature = "syntax")]
//! §4.2, §4.7. A partial header shares variables within a declaration.
//! Its uses reopen the inferred scheme, including dictionary obligations.
use yu_core::effect::nominal::syntax::{Cause, Prelude};

fn check(src: &str, types: &[(&str, &str)], expected: &[&str]) {
    let lib = Prelude::standard().unwrap();
    let (script, inferred) = lib
        .inspect_script(src.into())
        .unwrap_or_else(|e| panic!("{src}\n{e:?}"));
    let want: Vec<_> = types
        .iter()
        .map(|&(k, v)| (k.to_string(), Some(v.to_string())))
        .collect();
    assert_eq!(inferred, want, "{src}");
    let public: Vec<_> = script
        .schemes()
        .iter()
        .map(|(k, v)| (k.clone(), Some(v.to_string())))
        .collect();
    assert_eq!(public, want, "{src}");
    assert_eq!(script.run(&mut Vec::new(), 200).unwrap(), expected, "{src}");
}

#[test]
fn repeated_variables_share_the_equality_demand_before_and_after_use() {
    let header = "pub check_same(left:'a,right:'a)=left.eq right";
    let types = [("check_same", "'a -> 'a -> bool where 'a: Eq")];
    check(header, &types, &[]);
    check(
        &format!("{header}\ncheck_same(1,2)\ncheck_same true true\ncheck_same \"x\" \"y\""),
        &types,
        &["false", "true", "false"],
    );
    let src = format!("{header}\ncheck_same 1 true");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn both_directions_of_sharing_with_nominal_arguments_use_one_header_scope() {
    let src = "struct box 'a {v:'a}
our left(x:'a,y:box 'a) = (x,y.v)
our right(x:box 'a,y:'a) = (x.v,y)
our joined () = left 1 (box {v:true})
joined ()
left 2 (box {v:3})
right (box {v:true}) false";
    check(
        src,
        &[
            ("left", "'a -> box 'a -> ('a, 'a)"),
            ("right", "box 'a -> 'a -> ('a, 'a)"),
            ("joined", "() -> (int | bool, int | bool)"),
        ],
        &["(1, true)", "(2, 3)", "(true, false)"],
    );
}

#[test]
fn bare_variables_reopen_while_holes_and_distinct_names_remain_independent() {
    let src = r#"our id(x:'a) = x
our pair(x:'a,y:'b) = (x,y)
our loose(x:'a,y:_) = (x,y)
our pass = \(x:'a) -> x
(id 1,id true,id "text")
pair false 3
loose true 8
pass 7"#;
    check(
        src,
        &[
            ("id", "'a -> 'a"),
            ("pair", "'a -> 'b -> ('a, 'b)"),
            ("loose", "'a -> 'b -> ('a, 'b)"),
            ("pass", "'a -> 'a"),
        ],
        &["(1, true, \"text\")", "(false, 3)", "(true, 8)", "7"],
    );
}

#[test]
fn ordinary_ascriptions_do_not_introduce_parameter_binders() {
    let lib = Prelude::standard().unwrap();
    for src in ["1 as 'a", "my value:'a=1", "our wrong(x:'a):'a=1"] {
        assert!(lib.inspect_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn each_do_desugaring_introduces_its_own_lambda_parameter() {
    check(
        "my give k = k 3
my flag k = k true
our f () = {my x:'a = give do; my y:'a = flag(do); (x,y)}
f ()",
        &[("f", "() -> (int, bool)")],
        &["(3, true)"],
    );
}
