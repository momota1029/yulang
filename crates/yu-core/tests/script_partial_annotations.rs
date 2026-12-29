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
fn repeated_scalar_annotations_still_check_and_widen_each_argument() {
    let header = "pub twice(x: float) = x + x\nmy sample () =";
    check(
        &format!("{header} (twice 2.5, twice 3, twice 4.5)\nsample ()"),
        &[("twice", "float -> float")],
        &["(5.0, 6.0, 9.0)"],
    );
    let src = format!("{header} (twice 2.5, twice 3, twice true)\nsample ()");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(src.clone().into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
    let origins = err.origins.unwrap();
    assert_eq!(&src[origins.expected.range], "float");
    assert_eq!(&src[origins.actual.range], "true");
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
    for src in [
        "1 as 'a",
        "my value:'a=1",
        "our wrong(x:'a):'a=1",
        "(1,true) as ('a,_)",
        "my value:{a:'a} = {a:1,}",
    ] {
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

#[test]
fn tuple_parameters_share_the_header_scope_and_reopen_per_call() {
    check(
        r#"our swap(p:('a,'b)) = (p.1,p.0)
our pair(x:'a,p:('a,int)) = (x,p.0)
our joined () = pair 1 (true,2)
swap (1,"ok")
swap (true,2)
joined ()"#,
        &[
            ("swap", "('a, 'b) -> ('b, 'a)"),
            ("pair", "'a -> ('a, int) -> ('a, 'a)"),
            ("joined", "() -> (int | bool, int | bool)"),
        ],
        &[r#"("ok", 1)"#, "(2, true)", "(1, true)"],
    );
}

#[test]
fn record_parameters_share_names_but_each_hole_has_its_own_type() {
    check(
        r#"our pair(p:{x:'a,y:('a,_)},z:'a) = (p.x,p.y,z)
our loose(p:{x:_,y:_}) = (p.x,p.y)
our joined () = pair {x:1,y:(true,"hi")} 2
joined ()
loose {x:1,y:false,extra:0}"#,
        &[
            ("pair", "{x: 'a, y: ('a, 'b)} -> 'a -> ('a, ('a, 'b), 'a)"),
            ("loose", "{x: 'a, y: 'b} -> ('a, 'b)"),
            (
                "joined",
                "() -> (int | bool, (int | bool, str), int | bool)",
            ),
        ],
        &[r#"(1, (true, "hi"), 2)"#, "(1, false)"],
    );
}

#[test]
fn collections_in_products_share_the_element_binder() {
    check(
        r#"our swap(p:(list 'a,'a)):('a,list 'a)=(p.1,p.0)
our tagged(p:{xs:list 'a,y:opt 'a})=(p.y,p.xs)
swap ([1,2],3)
swap ([true],false)
tagged {xs:[2],y:just 3}"#,
        &[
            ("swap", "(list 'a, 'a) -> ('a, list 'a)"),
            ("tagged", "{xs: list 'a, y: opt 'a} -> (opt 'a, list 'a)"),
        ],
        &["(3, [1, 2])", "(false, [true])", "(opt::just 3, [2])"],
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "our bad(p:(list 'a,int)):'a = p.1",
        "our bad(p:{xs:list 'a,y:int}):'a = p.y",
        "our bad(p:(list 'a,'a)) = p\nbad (1,true)",
        "our bad(p:{xs:list 'a,y:'a}) = p\nbad {xs:true,y:1}",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn annotated_products_check_the_origins_of_returned_values() {
    check(
        r#"our first(p:('a,'b)):'a = p.0
our pack(x:'a,y:'b):{pair:('b,'a)} = {pair:(y,x),}
our unpack(p:{x:'a,y:'b}):('b,'a) = (p.y,p.x)
first (true,1)
pack 7 false
unpack {x:"x",y:2}"#,
        &[
            ("first", "('a, any) -> 'a"),
            ("pack", "'a -> 'b -> {pair: ('b, 'a)}"),
            ("unpack", "{x: 'a, y: 'b} -> ('b, 'a)"),
        ],
        &["true", "{pair: (false, 7)}", r#"(2, "x")"#],
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "our wrong(p:('a,'b)):'a = p.1",
        "our wrong(p:('a,'b)):int = p.0",
        "our wrong(p:{x:'a,y:'b}):'a = p.y",
        "our wrong(x:'a,y:'b):('a,'b) = (y,x)",
        "our wrong(x:'a):{x:'a} = {x:1,}",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn open_components_preserve_conversion_arity_and_field_requirements() {
    check(
        r#"our lift(x:'a):[] ('a,float) = (x,1)
our force(x:[_] ('a,float),y:'a) = (x,y)
our pick(p:{x:'a,y?:'a}) = p.x
lift true
force (1,2) false
pick {x:3,}
pick {x:true,y:2}"#,
        &[
            ("lift", "'a -> ('a, float)"),
            (
                "force",
                "('a, float) ['r[_]] -> 'a -> ['r] (('a, float), 'a)",
            ),
            ("pick", "{x: 'a, y?: 'a} -> 'a"),
        ],
        &["(true, 1.0)", "((1, 2.0), false)", "3", "true"],
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "our same(p:('a,'a)) = p.0 == p.1\nsame (1,true)",
        "our f(p:{x:'a,y:'a}) = p.x\nmy z:bool = f {x:true,y:1}",
        "our f(p:('a,int)) = p.0\nf (true,false)",
        "our f(p:{x:'a,y:int}) = p.x\nf {x:1,y:false}",
        "our f(p:{x:'a,y:int}) = p.x\nf {x:1,}",
        "our f(x:'a):[] ('a,float) = {say 3; (x,1)}",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
    let src = "our f(p:('a,'b)) = p.0\nf (1,)";
    assert_eq!(
        lib.compile_script(src.into()).err().unwrap().cause,
        Cause::Arity
    );
}

#[test]
fn result_holes_leave_the_other_parameter_binders_in_scope() {
    let src = r#"our keep(p:('a,'b)):('a,_)=(p.0,p.1)
our label(x:'a):{v:'a,n:_}={v:x,n:2}
keep (1,"a")
keep (true,2)
label "b""#;
    check(
        src,
        &[
            ("keep", "('a, 'b) -> ('a, 'b)"),
            ("label", "'a -> {n: int, v: 'a}"),
        ],
        &[r#"(1, "a")"#, "(true, 2)", r#"{n: 2, v: "b"}"#],
    );
}

#[test]
fn a_complete_header_still_checks_the_promised_result_binder() {
    check(
        "our keep(x:'a,y:any):'a=x\nour first(xs:list 'a):'a=xs[0]\nkeep true 1\nfirst [2,3]",
        &[("keep", "'a -> any -> 'a"), ("first", "list 'a -> 'a")],
        &["true", "2"],
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "our wrong(x:'a,y:any):'a=1",
        "our wrong(xs:list 'a):'a=1",
        "our wrong(x:'a,f:'a -> 'a):'a=1",
        "struct box 'a {v:'a}\nour wrong(x:box 'a):'a=1",
        "our keep(x:'a):('a,_)=(x,1)\nour bad():bool=(keep 3).0",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn list_product_components_keep_the_function_binders() {
    check(
        r#"our second(xs:list ('a,'b)):'b=xs[0].1
our pair(x:'a):list ('a,int)=[(x,2)]
second [(1,true)]
second [(true,"text")]
pair true"#,
        &[
            // §4.1. The unused first component occurs only negatively.
            ("second", "list (any, 'a) -> 'a"),
            ("pair", "'a -> list ('a, int)"),
        ],
        &["true", r#""text""#, "[(true, 2)]"],
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "our bad(xs:list ('a,'b)):'a=xs[0].1",
        "our bad(x:'a):list ('a,int)=[(false,2)]",
        "our first(xs:list ('a,int))=xs[0].0\nfirst [(1,false)]",
        "our first(xs:list ('a,int))=xs[0].0\nmy n:int=first [(true,2)]",
        "my xs:list ('a,int)=[(true,1)]",
        "our bad(xs:list (any,int)):int=xs[0].0",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn list_product_fields_preserve_the_width_of_open_cells() {
    check(
        r#"our read(xs:list {x:'a,y:int})=xs[0].x
our loose(xs:list {x:_,y:int})=xs[0].x
our opaque(xs:list (any,int))=xs[0].0
read [{x:true,y:2}]
read [{y:2,x:(true,"a")}]
loose [{x:(1,2),y:2}]
opaque [(false,1)]"#,
        &[
            ("read", "list {x: 'a, y: int} -> 'a"),
            ("loose", "list {x: 'a, y: int} -> 'a"),
            ("opaque", "list (any, int) -> any"),
        ],
        &["true", r#"(true, "a")"#, "(1, 2)", "false"],
    );
}

#[test]
fn callback_endpoints_share_the_binders_of_a_collection_result() {
    let src = r#"our lift(f:'a -> 'b, x:opt 'a):opt 'b=case x: just a -> just (f a), nil -> nil
our single(f:'a -> 'b, x:'a):list 'b=[f x]
lift (\x -> x+1) (just 2)
lift (\x -> true) nil
single (\x -> (x,true)) 2
single (\x -> "s") true"#;
    let types = [
        ("lift", "('a -> ['e] 'b) -> opt 'a -> ['e] opt 'b"),
        ("single", "('a -> ['e] 'b) -> 'a -> ['e] list 'b"),
    ];
    let roots = ["opt::just 3", "opt::nil", "[(2, true)]", r#"["s"]"#];
    check(src, &types, &roots);
    let alias = format!(
        "type items 'x=list 'x\n{}",
        src.replace(":list 'b", ":items 'b")
    );
    check(&alias, &types, &roots);
}

#[test]
fn unused_callback_results_cannot_be_forged_at_a_different_type() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "our wrong(f:'a -> 'b, x:'a):opt 'b=just x",
        "our wrong(f:'a -> 'b, x:'a):list 'b=[f 1]",
        "type items 'x=list 'x\nour wrong(f:'a -> 'b, x:'a):items 'b=[1]",
        "type items 'x=list 'x\nour wrong(f:'a -> 'b, x:'a):items 'b=[x]",
    ] {
        let err = lib.compile_script(src.into()).err().expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn projected_fixed_alias_components_do_not_gain_a_free_variable() {
    check(
        r#"type pair 'a=(any,'a)
type items 'a=list 'a
our second(x:pair int)=x.1
our first(x:items int)=x[0]
second (true,3)
first [2]"#,
        &[
            ("second", "(any, int) -> int"),
            ("first", "list int -> int"),
        ],
        &["3", "2"],
    );
}
