#![cfg(feature = "syntax")]
//! §4.7. A common type may be a union. Rejection needs a conflicting use.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};
use yu_core::recursive::branch::Error;

const COMPUTED: &str = "my id2 = (\\f -> f) (\\x -> x)\n";

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> Vec<String> {
    compile(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut Vec::new(), 100)
        .unwrap()
}

fn conflict(src: &str) {
    assert_eq!(
        compile(src).err().unwrap().cause,
        Cause::Branch(Error::Inconsistent),
        "{src}"
    );
}

#[test]
fn generalization_depends_on_the_rhs_and_survives_aliases() {
    let body = "if id2 true: (id2 1) + 1 else: 0";
    for value in [
        "my id2 = \\x -> x\n",
        "my id2 = ((\\x -> x))\n",
        "my f x=x\nmy id2=f\n",
    ] {
        assert_eq!(run(&format!("{value}{body}")), ["2"]);
    }
    conflict(&format!("{COMPUTED}{body}"));
    for body in [
        "my g=id2\nif g true: id2 1 + 1 else: 0",
        "my f a = id2 a\nif f true: f 1 + 1 else: 0",
        "my f g a = g a\nif f id2 true: f id2 1 + 1 else: 0",
        "my n:int = id2 4\nmy b:bool = id2 true\nn",
        "my b:bool = id2 true\nmy n:int = id2 4\nn",
    ] {
        conflict(&format!("{COMPUTED}{body}"));
    }
}

#[test]
fn compatible_bounds_do_not_force_equal_runtime_tags() {
    for (body, expected) in [
        ("id2 true\nid2 1", vec!["true", "1"]),
        ("my n:float=id2 1\nmy b:float=id2 1.5\nn+b", vec!["2.5"]),
        ("my n=1\nmy a=id2 n\nmy b=id2 true\nn+1", vec!["2"]),
        ("id2 (id2 2) + 1", vec!["3"]),
        (
            "my $a=0\nmy x=id2 ({&a=1;2})\nmy y=id2 ({&a=3;4})\n($a,x+y)",
            vec!["(3, 6)"],
        ),
    ] {
        assert_eq!(run(&format!("{COMPUTED}{body}")), expected);
    }
}

#[test]
fn partial_values_generalize_but_computed_arguments_stay_shared() {
    let calls = "my a=p true\nmy b=p false\nif a true: b 42 + 1 else: 0";
    assert_eq!(
        run(&format!("my keep x y z=z\nmy p=keep 1\n{calls}")),
        ["43"]
    );
    conflict(&format!("my keep x y z=z\nmy p=keep (0+1)\n{calls}"));
    assert_eq!(run("my pick x y=x\nmy p=pick 1\np true + p \"a\""), ["2"]);
    assert_eq!(
        run(&format!(
            "{COMPUTED}my f=(\\g -> g) (\\x -> x)\nif id2 true: f 1 + 1 else: 0"
        )),
        ["2"]
    );
}

const PARTIAL_IDENTITY: &str = "my keep x y = y\n";

#[test]
fn a_module_path_names_one_value_on_either_side_of_a_partial_application() {
    let src = r#"mod outer:
    pub mod ops:
        pub keep x y = y
        pub one = 1
error key_err:
    missing str
use outer::ops::keep
"#;
    for rhs in [
        "outer::ops::keep 1",
        "(outer::ops::keep) 1",
        "outer::ops::keep(outer::ops::one)",
        "outer::ops::keep: 1",
        "outer::ops::keep (outer::ops::keep 1)",
        "keep outer::ops::one",
        "keep key_err::wrap",
        "outer::ops::keep key_err::wrap",
    ] {
        let body = "if p true: p 41 + 1 else: 0";
        assert_eq!(run(&format!("{src}my p = {rhs}\n{body}")), ["42"]);
        assert_eq!(
            run(&format!(
                "{src}my check() =\n    my p = {rhs}\n    {body}\ncheck()"
            )),
            ["42"]
        );
    }
}

#[test]
fn qualified_calls_keep_computations_and_captured_weak_inputs_shared() {
    let src = r#"mod ops:
    pub id x = x
    pub keep x y = y
    pub apply f x = f x
    pub defaulted {n = 0} y = y
    pub shared = keep (0+1)
error key_err:
    missing str
"#;
    for rhs in [
        "ops::keep (0+1)",
        "ops::keep (key_err::wrap: 1)",
        "ops::id ops::id",
        "ops::defaulted {}",
        "ops::shared",
        "ops::apply ops::shared",
    ] {
        conflict(&format!("{src}my p = {rhs}\nif p true: p 41 + 1 else: 0"));
    }
}

#[test]
fn local_aliases_preserve_the_type_published_by_the_module() {
    let src = r#"mod ops:
    pub id x = x
    pub only_int: int -> int = id
    pub pair() = (id, ())
    pub shared = pair().0
"#;
    for (name, body) in [
        ("only_int", "p true"),
        ("shared", "if p true: p 41 + 1 else: 0"),
    ] {
        let source = format!("{src}my check() =\n    my p = ops::{name}\n    {body}\ncheck()");
        let error = compile(&source)
            .err()
            .expect("the binding keeps its constraints");
        assert_eq!(error.cause, Cause::InconsistentTypes, "{source}");
    }
}

#[test]
fn computed_product_projections_do_not_quantify_weak_callbacks_again() {
    let use_twice = "if p true: p 41+1 else: 0";
    for binding in [
        "my (p, _) = (keep (0+1), ())",
        "my {p} = {p:keep (0+1),}",
        "my r = (keep (0+1), ())\nmy (p, _) = r",
        "my r = {p:keep (0+1),}\nmy {p} = r",
        "my r = {p:keep (0+1),}\nmy p = r.p",
        "my (p, _) = (keep (0+1), ())\nmy q = p",
    ] {
        let body = if binding.ends_with("my q = p") {
            "if p true: q 41+1 else: 0"
        } else {
            use_twice
        };
        conflict(&format!("{PARTIAL_IDENTITY}{binding}\n{body}"));
    }
    for tuple in ["(old, old)", "(old, id old)"] {
        conflict(&format!(
            "{PARTIAL_IDENTITY}my id x=x\nmy old = keep (0+1)\nmy (p, q) = {tuple}\nif p true: q 41+1 else: 0"
        ));
    }
    conflict(&format!(
        "{PARTIAL_IDENTITY}my r={{p:keep (0+1),}}\nmy p=r.p\nmy q=r.p\nif p true: q 41+1 else: 0"
    ));
    for binding in [
        "my ((p,_),_) = ((keep (0+1),()),())",
        "my r={p:(keep (0+1),()),}\nmy (p,_)=r.p",
    ] {
        conflict(&format!("{PARTIAL_IDENTITY}{binding}\n{use_twice}"));
    }
    let public = format!("{PARTIAL_IDENTITY}pub (p, _) = (keep (0+1), ())");
    assert_eq!(
        compile(&public).unwrap().schemes()[0].1.to_string(),
        "'_a -> '_a"
    );
}

#[test]
fn independent_and_value_product_components_keep_their_own_types() {
    for binding in [
        "my (p, _) = (keep 1, ())",
        "my {p} = {p:keep 1,}",
        "my r = (keep 1, ())\nmy (p, _) = r",
    ] {
        assert_eq!(
            run(&format!(
                "{PARTIAL_IDENTITY}{binding}\nif p true: p 41+1 else: 0"
            )),
            ["42"]
        );
    }
    assert_eq!(
        run(&format!(
            "{PARTIAL_IDENTITY}my (p, q) = (keep (0+1), keep (0+2))\nif p true: q 41+1 else: 0"
        )),
        ["42"]
    );
    assert_eq!(
        run(&format!(
            "{PARTIAL_IDENTITY}my r={{p:{{a:keep (0+1),b:keep (0+2),}},}}\nmy p=r.p.a\nmy q=r.p.b\nif p true: q 41+1 else: 0"
        )),
        ["42"]
    );
    assert_eq!(
        run(&format!(
            "{PARTIAL_IDENTITY}my (p, _) = (keep (0+1), ())\np true\np 1"
        )),
        ["true", "1"]
    );

    let shadow = r#"my keep x y = y
my (p, _) = (keep (0+1), ())
our witness () =
    my p x = x
    if p true: p 41+1 else: 0
(witness(), p 9)"#;
    assert_eq!(run(shadow), ["(42, 9)"]);
}

#[test]
fn public_product_aliases_mark_only_the_weak_type_parameters() {
    let head = format!("{PARTIAL_IDENTITY}my r={{p:keep (0+1),}}\n");
    for (declaration, expected) in [
        ("pub {p}=r", "'_a -> '_a"),
        ("my {p}=r\npub q=p", "'_a -> '_a"),
        ("pub t=r", "{p: '_a -> '_a}"),
        ("pub t=(r,keep 1)", "({p: '_a -> '_a}, 'b -> 'b)"),
    ] {
        assert_eq!(
            compile(&format!("{head}{declaration}")).unwrap().schemes()[0]
                .1
                .to_string(),
            expected,
            "{declaration}"
        );
    }
}

#[test]
fn separate_exports_mark_their_own_captured_parameters() {
    let src = r#"my keep x y = y
my r = {p:keep (0+1),}
my s = {p:keep (0+2),}
pub first = (r, keep 1)
pub second = (keep 2, s)"#;
    let image = compile(src).unwrap();
    let [(first, left), (second, right)] = image.schemes() else {
        panic!("missing product schemes")
    };
    assert_eq!((first.as_str(), second.as_str()), ("first", "second"));
    assert_eq!(left.to_string(), "({p: '_a -> '_a}, 'b -> 'b)");
    assert_eq!(right.to_string(), "('a -> 'a, {p: '_b -> '_b})");
}

#[test]
fn a_stored_product_keeps_the_latent_effect_without_replaying_the_initializer() {
    let src = r#"act ask:
    our get: () -> int
my keep x y = ask::get()+y
my (p, _) = (keep ({say "init"; 1}), ())
catch p 3: ask::get(), k -> k 9
catch p 4: ask::get(), k -> k 9"#;
    let mut stdout = Vec::new();
    assert_eq!(
        compile(src).unwrap().run(&mut stdout, 100).unwrap(),
        ["12", "13"]
    );
    assert_eq!(stdout, b"init\n");
    let unhandled = src.replace("catch p 4: ask::get(), k -> k 9", "p 4");
    assert!(matches!(
        compile(&unhandled).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
}

#[test]
fn product_projections_link_by_position_and_field_name() {
    conflict(&format!(
        "{COMPUTED}my (a,b)=id2 (true,1)\nmy (c,d)=id2 (2,false)\nif a: c+1 else: 0"
    ));
    conflict(&format!(
        "{COMPUTED}my a=id2 {{x:true,y:1}}\nmy b=id2 {{y:false,x:2}}\nif a.x: b.x+1 else: 0"
    ));
    assert_eq!(
        run(&format!(
            "{COMPUTED}my a=id2 {{x:true,y:1}}\nmy b=id2 {{y:40,x:false}}\nif a.x: b.y+2 else: 0"
        )),
        ["42"]
    );
    assert_eq!(
        run(&format!(
            "{COMPUTED}my (a,b)=id2 (true,1)\nmy (c,d)=id2 (false,40)\nif a: d+2 else: 0"
        )),
        ["42"]
    );
}

#[test]
fn a_handler_generalizes_only_after_binding_value_arguments() {
    let head = "act ask:\n    our get: () -> int\nmy h(n: int, x: [ask] _) = catch x: ask::get(), k -> k n\n";
    assert_eq!(
        run(&format!("{head}if h 1 true: h 1 41 + 1 else: 0")),
        ["42"]
    );
    assert_eq!(
        run(&format!("{head}my p = h 1\np true\n41 | p")),
        ["true", "41"]
    );
    let calls = "my q = p\nif p true: (41 | q) + 1 else: 0";
    assert_eq!(run(&format!("{head}my p = h 1\n{calls}")), ["42"]);
    conflict(&format!("{head}my p = h (0+1)\n{calls}"));
}

#[test]
fn waiting_for_a_parameter_is_not_the_same_as_returning_a_function() {
    let calls = "if p true: p 42 + 1 else: 0";
    for value in [
        "keep 1",
        "keep(1)",
        "((keep) 1)",
        "keep (keep 1)",
        "keep []",
        "keep (\\x -> x)",
        "(\\x y -> y) 1",
    ] {
        assert_eq!(
            run(&format!("my keep x y=y\nmy p={value}\n{calls}")),
            ["43"]
        );
    }
    for calc in [
        "keep (0+1)",
        "keep [1]",
        "keep (id id)",
        "id id",
        "done 1",
        "init {}",
    ] {
        conflict(&format!(
            "my keep x y=y\nmy id x=x\nmy done x=\\y -> y\nmy init {{a=1}} x=x\nmy p={calc}\n{calls}"
        ));
    }
    conflict(&format!(
        "my id x=x\nmy w=id id\nmy apply f x=f x\nmy p=apply w\n{calls}"
    ));
}

#[test]
fn local_partial_aliases_reopen_only_the_remaining_parameters() {
    let program = |binding: &str| {
        format!(
            "my keep u v=v\nmy id x=x\nmy more a b c=c\nmy ap f x=f x\n\
         our test x =\n    {binding}\n    if p true: p 42 + 1 else: 0\ntest 1"
        )
    };
    for binding in [
        "my p=keep 1",
        "my p=keep(1)",
        "my p=(keep) 1",
        "my p=keep (keep 1)",
        "my p=(more 1) true",
        "my p=keep x",
        "my p=\\t -> t",
        "my p=(\\u v -> v) 1",
        "my p=(\\u v -> if true: v else: v) x",
        "my p=keep []",
        "my partial=more 1\n    my a=partial\n    my p=a true",
    ] {
        assert_eq!(run(&program(binding)), ["43"], "{binding}");
    }
    for binding in [
        "my p=keep (1+2)",
        "my p=keep [1]",
        "my p=keep (id id)",
        "my p=id id",
        "my w=id id\n    my p=ap w",
        "my w=id id\n    my p=\\v -> w v",
    ] {
        assert_eq!(
            compile(&program(binding)).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{binding}"
        );
    }
}

#[test]
fn repeated_prefixes_share_only_the_closed_interface() {
    let src = "my apply f x = f x\nmy identity x=x\nour p=apply identity\nour q=apply identity\n";
    let image = compile(&format!("{src}if p true: q 41 + 1 else: 0")).unwrap();
    let [(p, left), (q, right)] = image.schemes() else {
        panic!("missing prefix schemes")
    };
    assert_eq!((p.as_str(), q.as_str()), ("p", "q"));
    assert!(std::sync::Arc::ptr_eq(left, right));
    assert_eq!(image.run(&mut Vec::new(), 100).unwrap(), ["42"]);
    assert!(compile(&format!("{src}my bad:int=q true\nbad")).is_err());

    // The same function and arguments, in different order, need different schemes.
    let order = "my first f g x=f x\nmy yes x=true\nmy number x=42\nour p=first yes number\nour q=first number yes\n";
    let image = compile(&format!("{order}if p 0: q 0 else: 0")).unwrap();
    let [(_, left), (_, right)] = image.schemes() else {
        panic!("missing ordered schemes")
    };
    assert!(!std::sync::Arc::ptr_eq(left, right));
    assert_eq!(image.run(&mut Vec::new(), 100).unwrap(), ["42"]);
}

#[test]
fn repeated_prefixes_keep_the_weak_input_shared() {
    conflict(&format!(
        "{COMPUTED}my apply f x=f x\nmy p=apply id2\nmy q=apply id2\nif p true: q 41 + 1 else: 0"
    ));
}

#[test]
fn separate_closures_share_an_interface_without_confusing_result_bounds() {
    let src = r#"my apply f x = f x
our a = apply (\_ -> 20)
our b = apply (\_ -> 22)
our flag = apply (\_ -> true)
our same = apply (\x -> x)
if flag 0: a true + b "B" else: 0"#;
    let image = compile(src).unwrap();
    let [(_, a), (_, b), (_, flag), (_, same)] = image.schemes() else {
        panic!("missing closure schemes")
    };
    assert!(std::sync::Arc::ptr_eq(a, b));
    assert!(!std::sync::Arc::ptr_eq(a, flag));
    assert!(!std::sync::Arc::ptr_eq(a, same));
    assert_eq!(image.run(&mut Vec::new(), 100).unwrap(), ["42"]);
}

#[test]
fn empty_rows_contribute_an_array_lower_bound_to_the_shared_element() {
    for rows in ["[[]]", "[[], [1]]", "[[1], []]"] {
        let source = format!("my r={rows}\nmy alias=r\nmy f(x:list (list int))=x\nf alias\nr");
        assert_eq!(run(&source), [rows, rows]);
        let a = "my a:array (array int)=r";
        let b = "my b:list (list int)=r";
        conflict(&format!("my r={rows}\n{a}\n{b}"));
        conflict(&format!("my r={rows}\n{b}\n{a}"));
    }
}

#[test]
fn writing_nested_literal_reopens_empty_rows_as_lower_bounds() {
    for rows in ["[[]]", "[[], [7]]", "[[7], []]"] {
        for inner in ["list", "array"] {
            let src = format!(
                "my put &p= &p[0]={rows}
my $xs:list (list ({inner} int))=[[[1],[2]]]
{{put &xs; $xs}}"
            );
            assert_eq!(run(&src), [format!("[{rows}]")]);
        }
    }
    let src = "my put &p= {my row:list (array int)=[[],[7]]; &p[0]=row}
my $xs:list (list (list int))=[[[1]]]
{put &xs; $xs}";
    assert_eq!(compile(src).err().unwrap().cause, Cause::InconsistentTypes);
}

#[test]
fn declared_list_elements_keep_presence_under_aliases_and_products() {
    conflict("my xs:list {x?:int}=[{}]\nmy ys:list {x:int}=xs");
    conflict("my xs:array {x:int}=[{x:3,}]\nmy ys:list {x?:int}=xs");
    conflict(
        "my xs:list ({x:int},bool)=[({x:3,},true)]
my ys:list ({x?:int},bool)=xs",
    );
    conflict(
        "my $r:list {x:int,y?:bool}=[]
my xs:list {x:int}=[{x:3,y:true}]
{&r=xs; $r}",
    );
    let src = "our make():list {v:{x?:int},}=[{v:{x:3,},}]
my ys:list {v:{y?:int},}=make()";
    assert_eq!(compile(src).err().unwrap().cause, Cause::InconsistentTypes);

    // Construction can still hide extra fields. Reopening does not
    // infer a mandatory field from the one present row.
    let src = "my xs:array {x?:int}=[{x:3,y:true}]
my ys:list {x?:int}=xs
case ys[0]: {x=0} -> x";
    assert_eq!(run(src), ["3"]);
}

#[test]
fn inferred_aliases_keep_the_invariant_presence_of_a_list_item() {
    for a in ["a", "$a"] {
        let src = format!("my {a}:list {{x:any}}=[{{x:7,}}]\nmy ys = {a}");
        conflict(&format!("{src}\nmy w:list {{x?:any}}=ys"));
        conflict(&format!("{src}\nmy w:list {{x:any,y?:int}}=ys"));
        assert_eq!(
            run(&format!("{src}\nmy w:list {{x:any}}=ys\nw[0]")),
            ["{x: 7}"]
        );
    }
}

#[test]
fn an_empty_call_keeps_its_length_when_its_element_is_solved_later() {
    let src = "my empty () = []\nmy x = empty()\nmy y:list (int,int) = x\ny";
    assert_eq!(run(src), ["[]"]);
    let src = "my empty () = []\nmy $xs:list (int,float) = empty()\n&xs=[(7,1)]\n$xs";
    assert_eq!(run(src), ["()", "[(7, 1.0)]"]);
}

#[test]
fn an_inferred_cell_reuses_the_later_dynamic_field_through_a_mapped_constructor() {
    for init in ["[(7,8)].map id", "get()"] {
        let src = format!(
            "my id x=x
my get()=[(7,8)].map id
my $xs = {init}
my old:list (any,int) = $xs
&xs[0]=((1,true),9)
(old,$xs)"
        );
        assert_eq!(run(&src), ["()", "([(7, 8)], [((1, true), 9)])"]);
        assert!(compile(&src.replace("any,int", "int,int")).is_err());
        if init == "get()" {
            assert!(compile(&src.replace("get()=", "get():list (int,int)=")).is_err());
        }
    }
}

#[test]
fn a_forwarded_row_uses_the_optional_field_layout_of_the_invariant_type() {
    let src = "my id x=x
my get()=[{k:7,}].map id
my $xs=get()
my old:list {k:int,x?:any} = $xs
&xs[0]={k:9,x:(2,true)}
(old,$xs)";
    assert_eq!(run(src), ["()", "([{k: 7}], [{k: 9, x: (2, true)}])"]);
    assert!(compile(&src.replace("get()=", "get():list {k:int}=")).is_err());
    assert!(compile(&src.replace("k:9", "k:false")).is_err());
}

#[test]
fn a_mutable_sequence_has_one_weak_element_even_when_initially_empty() {
    for init in ["[]", "[7,8]", "[7]+[8]"] {
        let src = format!("my $a = {init}\nmy &alias = &a\nmy $p = $alias");
        let fixed = "my q:list int = $a";
        for read in ["$a", "$alias", "$p"] {
            let opaque = format!("my v:list any = {read}");
            conflict(&format!("{src}\n{fixed}\n{opaque}"));
            conflict(&format!("{src}\n{opaque}\n{fixed}"));
        }
    }
    let src =
        "my empty=[]\nmy $a=empty\nmy $b=empty\nmy q:list int = $a\nmy v:list any = $b\n(q,v)";
    assert_eq!(run(src), ["([], [])"]);
}

#[test]
fn a_list_view_cannot_relax_the_invariant_head_of_a_weak_row() {
    let src = "my $a = [[7]]";
    let array = "my q:list (array int) = $a";
    let list = "my v:list (list int) = $a";
    conflict(&format!("{src}\n{array}\n{list}"));
    conflict(&format!("{src}\n{list}\n{array}"));
    assert_eq!(run(&format!("{src}\n{list}\nv")), ["[[7]]"]);
    assert_eq!(run(&format!("{src}\n{array}\nq")), ["[[7]]"]);
}

#[test]
fn nested_literal_keeps_one_open_element_across_bindings() {
    let src = "my r=[[3,6]]\nmy alias=r\nmy f (x:list (list float))=x\nf alias\nr";
    assert_eq!(run(src), ["[[3.0, 6.0]]", "[[3.0, 6.0]]"]);
    let a = "my a:array (array float)=r";
    let b = "my b:list (list float)=r";
    conflict(&format!("my r=[[3]]\n{a}\n{b}"));
    conflict(&format!("my r=[[3]]\n{b}\n{a}"));
}
