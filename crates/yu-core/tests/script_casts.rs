#![cfg(feature = "syntax")]
//! §6.5. Direct conversions at argument boundaries use the same
//! constraints as annotations, even after the callee's scheme is opened.
use yu_core::effect::nominal::syntax::{Cause, Prelude};

const RULES: &str = "struct user_id {raw:int}
cast(x:user_id): int = x.raw
cast(x:int): user_id = user_id {raw:x}";

fn check(source: &str, types: &[(&str, &str)], results: &[&str]) {
    let lib = Prelude::standard().unwrap();
    let (_, inferred) = lib
        .inspect_script(source.into())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    let expected = types
        .iter()
        .map(|&(name, ty)| (name.to_owned(), Some(ty.to_owned())))
        .collect::<Vec<_>>();
    assert_eq!(inferred, expected, "{source}");
    let script = lib
        .compile_script(source.into())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    assert_eq!(
        script.run(&mut Vec::new(), 200).unwrap(),
        results,
        "{source}"
    );
}

#[test]
fn direct_casts_respect_each_annotated_parameter_in_both_call_forms() {
    let src = format!(
        "{RULES}
our f (x:int) = x
our g (x:user_id) = x.raw
our x = f (user_id {{raw:1}})
our y = f(user_id {{raw:2}})
our z = g 3
our w = g(4)
(x,y,z,w)"
    );
    check(
        &src,
        &[
            ("f", "int -> int"),
            ("g", "user_id -> int"),
            ("x", "int"),
            ("y", "int"),
            ("z", "int"),
            ("w", "int"),
        ],
        &["(1, 2, 3, 4)"],
    );
}

#[test]
fn consuming_a_value_does_not_change_the_source_or_its_other_uses() {
    let src = format!(
        "{RULES}
my f (x:int) = x
our read (x:user_id) = f x
our id = user_id {{raw:7}}
our raw = f(id)
read id"
    );
    check(
        &src,
        &[
            ("read", "user_id -> int"),
            ("id", "user_id"),
            ("raw", "int"),
        ],
        &["7"],
    );
}

#[test]
fn no_implicit_path_or_list_mapping_is_introduced() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "struct user_id {raw:int}\nmy f (x:int) = x\nf (user_id {raw:1})".to_owned(),
        format!("{RULES}\nmy f (x:bool) = x\nf (user_id {{raw:1}})"),
        format!("{RULES}\nmy xs:list int = [1]\nmy f (ys:list float) = ys\nf xs"),
    ] {
        let err = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn argument_boundaries_are_available_before_any_initializer_runs() {
    let src = format!(
        "{RULES}
my f (x:int) = x
our read (x:user_id) = f x
our c (x:user_id) = f(x)
our literal () = f (user_id {{raw:2}})
read (user_id {{raw:7}})
c (user_id {{raw:8}})
literal ()"
    );
    check(
        &src,
        &[
            ("read", "user_id -> int"),
            ("c", "user_id -> int"),
            ("literal", "() -> int"),
        ],
        &["7", "8", "2"],
    );
}

#[test]
fn a_cast_cannot_prove_its_own_body() {
    let lib = Prelude::standard().unwrap();
    for body in ["x", "f x"] {
        let src =
            format!("struct user_id {{raw:int}}\nmy f (x:int) = x\ncast(x:user_id): int = {body}");
        assert!(lib.inspect_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn a_delayed_call_result_can_feed_either_form_of_application() {
    let src = format!(
        "{RULES}
my f (x:int) = x
my make (x:int) = user_id {{raw:x}}
my read (x:user_id) = x.raw
our a = f(make(1))
our b = f (make(2))
our c = read(f(3))
our d = read (f(4))
(a,b,c,d)"
    );
    check(
        &src,
        &[("a", "int"), ("b", "int"), ("c", "int"), ("d", "int")],
        &["(1, 2, 3, 4)"],
    );
}

#[test]
fn subtype_widening_and_branch_joins_are_not_replaced_by_user_rules() {
    check(
        "cast(x:int): float = 99.0
cast(x:int): bool = false
my f (x:float) = x
our n = f 1
our choose (x:bool) = if x: 1 else: false
our r = choose 1
n
r",
        &[
            ("n", "float"),
            ("choose", "bool -> int | bool"),
            ("r", "int | bool"),
        ],
        &["1.0", "false"],
    );
}

#[test]
fn local_components_see_the_rule_and_its_body_can_use_a_helper() {
    check(
        "struct user_id {raw:int}
my raw (x:user_id) = x.raw
cast(x:user_id): int = raw x
my f (x:int) = x
our read (x:user_id) =
    my h (y:user_id) = f y
    h x
read (user_id {raw:9})",
        &[("read", "user_id -> int")],
        &["9"],
    );
}

#[test]
fn late_scalar_producers_use_the_same_direct_conversion() {
    let src = format!(
        "{RULES}
my id x=x
my g (x:user_id) = x.raw
our a = g (1 + 2)
our b = g(id(1 + 2))
our c (x:int) = g (x + 1)
our d (x:bool) = g (if x: 1 else: 2)
our e:user_id = 1 + 2
(a,b,c 3,d false,e.raw)"
    );
    check(
        &src,
        &[
            ("a", "int"),
            ("b", "int"),
            ("c", "int -> int"),
            ("d", "bool -> int"),
            ("e", "user_id"),
        ],
        &["(3, 3, 4, 2, 3)"],
    );
}

#[test]
fn conversion_sources_must_be_known_without_the_consumer() {
    let decl = format!("{RULES}\nmy g (x:user_id) = x.raw");
    check(
        &format!("{decl}\nour f x = g x\nf (user_id {{raw:9}})"),
        &[("f", "user_id -> int")],
        &["9"],
    );
    for value in ["1.0 + 2.0", "if true: 1 else: false"] {
        let src = format!("{decl}\ng ({value})");
        let error = Prelude::standard()
            .unwrap()
            .inspect_script(src.clone().into())
            .err()
            .expect(&src);
        assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
    }
}

fn results(body: &str, expected: &str) {
    let src = format!("{RULES}\nmy u = user_id {{raw:7}}\nmy use_int(n:int) = n + 1\n{body}");
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.clone().into())
        .unwrap_or_else(|e| panic!("{src}\n{e:?}"));
    assert_eq!(
        script.run(&mut Vec::new(), 200).unwrap(),
        [expected],
        "{src}"
    );
}

fn refused(body: &str) {
    let src = format!("{RULES}\nmy u = user_id {{raw:7}}\n{body}");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(src.clone().into())
        .err()
        .expect(&src);
    assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
}

#[test]
fn a_conversion_reaches_each_covariant_component() {
    for (body, expected) in [
        (
            "my p = (u,\"a\")\nmy q:(int,str) = p\n(q, p.0.raw)",
            "((7, \"a\"), 7)",
        ),
        (
            "my q:((int,str),user_id) = ((u,\"a\"),3)\n(q.0, q.1.raw)",
            "((7, \"a\"), 3)",
        ),
        (
            "my id x = x\nmy q:(int,str) = id (u,\"a\")\nq",
            "(7, \"a\")",
        ),
        ("my f(x:user_id):(int,str) = (x,\"a\")\nf u", "(7, \"a\")"),
        (
            "my r = {x:u, y:\"a\"}\nmy q:{x:int} = r\n(q.x, r.x.raw)",
            "(7, 7)",
        ),
        ("my f(p:{x:int}) = p.x\nf {x:u}", "7"),
        (
            "struct box 'a {value:'a}\nmy b = box {value:u}\nmy c:box int = b\n(c.value, b.value.raw)",
            "(7, 7)",
        ),
        (
            "struct p {a:int, b:int}\nmy c = p {a:u, b:2}\nc.a * 10 + c.b",
            "72",
        ),
    ] {
        results(body, expected);
    }
}

#[test]
fn a_conversion_reaches_the_payload_of_a_finite_enum() {
    for (body, expected) in [
        (
            "my f b = if b: opt::just u else: opt::nil\nmy c:opt int = f true\nmy d:opt int = f false\n(c,d)",
            "(opt::just 7, opt::nil)",
        ),
        (
            "my c:opt (opt int) = opt::just (opt::just u)\nc",
            "opt::just(opt::just 7)",
        ),
        (
            "enum e 'a:\n    n\n    p 'a int\nmy v = e::p u 2\nmy c:e int = v\ncase c:\n    e::p x y -> x + y\n    e::n -> 0",
            "9",
        ),
        (
            "enum e 'a 'b:\n    l 'a\n    r 'b\nmy c:e int str = e::l u\ncase c:\n    e::l x -> x\n    e::r _ -> 0",
            "7",
        ),
    ] {
        results(body, expected);
    }
}

#[test]
fn a_function_converts_its_inputs_and_its_result_on_every_call() {
    for (body, expected) in [
        ("my h(f:user_id->int) = f u + f 1\nh use_int", "10"),
        (
            "my h(f:int->int) = f 3\nmy mk(n:int) = user_id {raw:n}\nh mk",
            "3",
        ),
        (
            "my h(f:user_id->int) = f u\nmy g(n:int) = user_id {raw:n+1}\nh g",
            "8",
        ),
        ("my h(f:user_id->int) = f u\nh (\\n -> n)", "7"),
        (
            "my h(f:user_id->int) = f u\nmy k(f:int->int) = h f\nk use_int",
            "8",
        ),
        (
            "my h(f:user_id->int) = f u\nmy inc n = use_int n\nh inc",
            "8",
        ),
    ] {
        results(body, expected);
    }
}

#[test]
fn an_inferred_parameter_has_one_type_for_all_of_its_uses() {
    for (body, expected) in [
        (
            "my ap x = (use_int x, x + 1)\n(ap 1, ap u)",
            "((2, 2), (8, 8))",
        ),
        (
            "my g p = (use_int p.x, p.x + 1)\nmy r = {x:u, y:2}\n(g r, r.x.raw)",
            "((8, 8), 7)",
        ),
    ] {
        results(body, expected);
    }
}

#[test]
fn an_invariant_argument_is_never_converted() {
    for body in [
        "my xs = [u]\nmy ys:list int = xs",
        "my ys:(list int,int) = ([u],1)",
        "my c:opt (list int) = opt::just [u]",
        "enum t 'a:\n    leaf\n    node 'a (t 'a)\nmy c:t int = t::node u t::leaf",
        "enum t 'a:\n    n\n    many (list 'a)\nmy c:t int = t::many [u]",
    ] {
        refused(body);
    }
}

#[test]
fn every_component_needs_its_own_rule() {
    for body in [
        "my q:(int,int) = (u,\"a\")",
        "my h(f:user_id->int) = f u\nmy g(n:str) = 1\nh g",
        "my c:opt str = opt::just u",
    ] {
        refused(body);
    }
}

const MIXED: &str = "my f b = if b: u else: 1\n";

fn mixed(body: &str, expected: &str) {
    results(&format!("{MIXED}{body}"), expected);
}

#[test]
fn a_branch_keeps_the_value_of_the_arm_that_ran() {
    for (body, expected) in [
        ("(f true, f false)", "(user_id { raw: 7 }, 1)"),
        (
            "my g n = if n == 0: u elsif n == 1: 1 elsif n == 2: (1,2) else: \"s\"\n(g 0, g 1, g 2, g 3)",
            "(user_id { raw: 7 }, 1, (1, 2), \"s\")",
        ),
        (
            "my g b = if b: opt::just (f b) else: opt::just (1,2)\n(g true, g false)",
            "(opt::just(user_id { raw: 7 }), opt::just (1, 2))",
        ),
        (
            "my g b = if b: (u,1) else: (1,2)\n((g true).0, (g false).0, (g true).1 + (g false).1)",
            "(user_id { raw: 7 }, 1, 3)",
        ),
        (
            "struct box 'a {value:'a}\nmy g b = box {value:f b}\n((g true).value, (g false).value)",
            "(user_id { raw: 7 }, 1)",
        ),
        (
            "my g b = (\\n -> (f b, n))\nmy h = g true\nh 3",
            "(user_id { raw: 7 }, 3)",
        ),
        ("my id x = x\nid (f true)", "user_id { raw: 7 }"),
    ] {
        mixed(body, expected);
    }
}

#[test]
fn an_expected_type_converts_only_the_members_that_need_it() {
    for (body, expected) in [
        (
            "my g b =\n    my x:int = f b\n    x\n(g true, g false)",
            "(7, 1)",
        ),
        ("my g(b:bool):int = f b\n(g true, g false)", "(7, 1)"),
        ("(use_int (f true), use_int (f false))", "(8, 2)"),
        (
            "my g(x:user_id) = x.raw * 10\n(g (f true), g (f false))",
            "(70, 10)",
        ),
        ("my ap x = use_int x\n(ap (f true), ap (f false))", "(8, 2)"),
        ("my x:(int,int) = (f true, f false)\nx", "(7, 1)"),
        (
            "struct box 'a {value:'a}\nmy g b = box {value:f b}\nmy x:box int = g true\n(x.value, (g false).value)",
            "(7, 1)",
        ),
        (
            "my g b = opt::just (f b)\nmy x:opt int = g true\nmy y:opt int = g false\n(x,y)",
            "(opt::just 7, opt::just 1)",
        ),
        ("my h(k:bool->int) = k true + k false\nh f", "8"),
        // Every member uses its own rule.
        (
            "struct o {r:int}\ncast(x:o): int = x.r * 100\nmy g n = if n == 0: u elsif n == 1: 1 else: o {r:3}\nmy h n =\n    my x:int = g n\n    x\n(h 0, h 1, h 2)",
            "(7, 1, 300)",
        ),
    ] {
        mixed(body, expected);
    }
}

#[test]
fn a_converted_union_keeps_its_source_type() {
    check(
        &format!(
            "{RULES}
struct box 'a {{value:'a}}
my u = user_id {{raw:7}}
our f b = if b: u else: 1
our g b = box {{value:f b}}
our h b = if b: (u,\"a\") else: (1,\"b\")
our c (b:bool):int = f b
(f true, c true, c false)"
        ),
        &[
            ("f", "bool -> (int | user_id)"),
            ("g", "bool -> box (int | user_id)"),
            ("h", "bool -> ((int | user_id), str)"),
            ("c", "bool -> int"),
        ],
        &["(user_id { raw: 7 }, 7, 1)"],
    );
}

#[test]
fn every_member_of_a_union_needs_its_own_rule() {
    for body in [
        "my g b = if b: u else: \"s\"\nmy x:int = g true",
        "my g n = if n == 0: u elsif n == 1: 1 else: \"s\"\nmy use_int(n:int) = n\nuse_int (g 0)",
        "my g b = if b: (1,2) else: u\nmy x:int = g false",
        "my x:float = f true",
        "my x:(int,int) = if true: (u,1) else: (1,\"s\")",
    ] {
        refused(&format!("{MIXED}{body}"));
    }
}

// Mixed scalars share one untagged register, so a rule for one of them
// cannot be selected at run time.
#[test]
fn a_rule_is_not_selected_between_mixed_scalars() {
    refused("cast(x:str): int = 9\nmy g b = if b: \"s\" else: 1\nmy x:int = g true");
}

#[test]
fn a_mixed_value_is_refused_where_its_member_is_unknown() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "[u,1]",
        "f true == f false",
        "f true + 1",
        "(f true).raw",
        "(f true) 1",
        "my xs:list int = [f true]",
        "case f true:\n    x -> x",
        "my g b =\n    my $x = f b\n    $x\ng true",
    ] {
        let src = format!("{RULES}\nmy u = user_id {{raw:7}}\n{MIXED}{body}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn a_branch_preserves_an_entire_closure_list() {
    let source = include_str!("fixtures/closure-list-choice.yu");
    let lib = Prelude::standard().unwrap();
    let (_, inferred) = lib.inspect_script(source.into()).unwrap();
    let expected = [
        ("pick", "bool -> (int | array (int -> int))"),
        ("reverse", "bool -> (int | array (int -> int))"),
        ("captured", "int -> bool -> (int | array (int -> int))"),
    ]
    .map(|(name, ty)| (name.to_owned(), Some(ty.to_owned())));
    assert_eq!(inferred, expected);
    let script = lib.compile_script(source.into()).unwrap();
    let mut bytes = Vec::new();
    assert_eq!(
        script.run(&mut bytes, 65536).unwrap(),
        ["([<closure>], 1, 1, [<closure>], [<closure>], 1, [<closure>], 1)"]
    );
    // The branches execute once in order. Display never calls a stored
    // function, so the latent say 999 is absent.
    assert_eq!(bytes, b"41\n0\n");
}

#[test]
fn closure_list_choice_does_not_enable_unchecked_uses() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "my xs:list int = [f true]",
        "f true == f false",
        "case f true:\n    x -> x",
        "my g b = {my $x = f b; $x}\ng true",
    ] {
        let source = format!(
            r"our f(b:bool) = if b: [\(x:int) -> x+1] else: 1
{body}"
        );
        assert!(
            lib.compile_script(source.clone().into()).is_err(),
            "{source}"
        );
    }
}
