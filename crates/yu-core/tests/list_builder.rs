#![cfg(feature = "syntax")]

use yu_core::{
    effect::nominal::syntax::{Cause, Prelude},
    interval::list::{Error, Parameter},
};

#[test]
fn one_element_variable_and_separate_construction_sites() {
    let src = "my f x = [1, x, x]";
    let f = Prelude::standard()
        .unwrap()
        .list_builder(src.into())
        .unwrap();
    assert!(f.copies());
    assert_eq!(f.fixed(), ["int"]);
    let xs = ["frac".to_owned()];
    let mut bound = f.bind(99, &xs);
    assert_eq!(bound.center(), 99);
    let lower = bound.lower();
    assert_eq!(
        lower.iter().map(|x| x.as_str()).collect::<Vec<_>>(),
        ["frac", "int"]
    );
    let mut sites = Vec::new();
    bound
        .require("frac".to_owned(), |span, ty, target| {
            sites.push(src[span.clone()].trim());
            if ty == target || ty == "int" {
                Ok(())
            } else {
                Err(())
            }
        })
        .unwrap();
    assert_eq!(sites, ["1", "x", "x"]);
    assert_eq!(
        bound.require("float".into(), |_, _, _| Ok::<_, ()>(())),
        Err(Error::Conflict)
    );
    assert_eq!(
        bound.finish().parameter,
        Parameter::Expected("frac".to_owned())
    );
    for fresh in ["float", "new::opaque"] {
        let arg = [fresh.to_owned()];
        assert_eq!(f.bind(100, &arg).lower()[0], fresh);
    }
}

#[test]
fn nil_cons_and_later_user_id_cast() {
    let lib = Prelude::standard().unwrap();
    let empty = lib.list_literal("[]".into()).unwrap();
    let built = empty.bind(13, &[]);
    assert_eq!(built.center(), 13);
    assert!(built.lower().is_empty());
    let one = lib.list_literal("[1]".into()).unwrap();
    let mut value = one.bind(14, &[]);
    assert_eq!(value.lower()[0], "int");
    assert!(value.target().is_none());
    value
        .require("user_id".to_owned(), |pos, src, dst| {
            assert_eq!((src.as_str(), dst.as_str()), ("int", "user_id"));
            assert_eq!(&"[1]"[pos.clone()], "1");
            Ok::<_, ()>(())
        })
        .unwrap();
    assert_eq!(
        value.finish().parameter,
        Parameter::Expected("user_id".into())
    );
}

#[test]
fn a_rejected_union_member_preserves_the_original_site() {
    let src = "my f x = [1, x]";
    let f = Prelude::standard()
        .unwrap()
        .list_builder(src.into())
        .unwrap();
    let arg = ["int".to_owned(), "str".to_owned()];
    let mut b = f.bind(80, &arg);
    assert_eq!(b.lower().len(), 2);
    let err = b.require(
        "int".into(),
        |_, a, t| if a == t { Ok(()) } else { Err(a.clone()) },
    );
    let Err(Error::Boundary { site, cause }) = err else {
        panic!("str must be rejected")
    };
    assert_eq!(cause, "str");
    assert_eq!(src[site].trim(), "x");
    assert_eq!(b.target(), None);
}

#[test]
fn float_and_eof_fallback() {
    let lib = Prelude::standard().unwrap();
    let f = lib
        .list_literal("[1, 1.25, 1, true, \"x\"]".into())
        .unwrap();
    let plan = f.bind(8, &[]).finish();
    let Parameter::Union(ts) = plan.parameter else {
        panic!("no cast required")
    };
    assert_eq!(
        ts.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
        ["int", "float", "bool", "str"]
    );
    assert_eq!(plan.elements.len(), 5);
    assert_eq!(
        lib.list_literal("[1.0e309]".into()).unwrap_err().cause,
        Cause::FloatRange
    );
    assert!(lib.list_builder("my f x = [1, y]".into()).is_err());
    assert!(lib.list_builder("my f x = [..x]".into()).is_err());
}
