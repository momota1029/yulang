#![cfg(feature = "syntax")]
//! §6.5. Conversions at argument boundaries use the same
//! constraints as annotations, even after the callee's scheme is opened.
use yu_core::effect::nominal::syntax::{Cause, Prelude};

#[path = "script_casts/callbacks.rs"]
mod callbacks;
#[path = "script_casts/parametric.rs"]
mod parametric;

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

// The list has the layout of the converted results, also when it is empty.
#[test]
fn a_fold_stores_the_converted_results_of_its_function() {
    for (body, expected) in [
        (
            "my h(f:int->user_id) = [1,2].map f\n(h: \\n -> n)[1].raw",
            "2",
        ),
        (
            "my h(f:int->user_id): list user_id = [1,2].map f\n(h: \\n -> n)[1].raw",
            "2",
        ),
        (
            "my h(f:int->user_id): int =\n    my xs = [1,2].map f\n    xs[1].raw\nh: \\n -> n",
            "2",
        ),
        (
            "my h(f:int->user_id) xs = xs.map f\n((h (\\n -> n) []) + [u])[0].raw",
            "7",
        ),
        (
            "my h(f:user_id->int) = [u,u].map f\n(h: \\x -> x)[1] + 1",
            "8",
        ),
        (
            "my h(f:int->int) = [1,2].map f\n(h: \\n -> user_id {raw:n})[1] + 1",
            "3",
        ),
    ] {
        results(body, expected);
    }
    refused("my h(f:int->user_id) = [1,2].map f\nh: \\n -> \"a\"");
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
fn a_deferred_read_only_converts_the_anonymous_argument() {
    check(
        "struct U {raw:int}
struct R {x:int}
cast(x:U): int = x.raw + 10
my inc(n:int)=n+1
my g p=(inc p.x,p.x+1)
my r={x:U {raw:7}, y:0}
(g r,g (R {x:2}),r.x.raw)",
        &[],
        &["((18, 18), (3, 3), 7)"],
    );
    refused("struct R {x:int}\nmy f(p:{x:int})=p.x\nf (R {x:2})");
    refused("my f(xs:list {x:int,y:int})=xs[0].x\nmy vs:list {x:user_id,y:int}=[{x:u,y:0}]\nf vs");
}

#[test]
fn an_omission_probe_keeps_the_cast_at_the_call_site() {
    let src = "struct U {raw:int}
my inc(n:int)=n+1
my xs:list {x:U,y:int}=[{x:U {raw:7},y:0}]
my r=xs[0]
my send(v:{x:U,y:int},f)=f v
my g p=(inc p.x,p.x+1)
mod a:
    cast(x:U): int = x.raw + 10
    pub f()=(g(r),send(r,g))
a::f()";
    check(
        src,
        &[("a::f", "() -> ((int, int), (int, int))")],
        &["((18, 18), (18, 18))"],
    );
}

#[test]
fn a_mapped_record_uses_the_rules_where_the_callback_was_passed() {
    let src = "struct U {raw:int}
cast(x:U): int = x.raw + 100
my inc(n:int)=n+1
my g p=(inc p.x,p.x+1)
mod a:
    cast(x:U): int = x.raw + 10
    pub f (xs:list {x:U,y:int})=xs.map g
my vs:list {x:U,y:int}=[{x:U {raw:7},y:0}]
(a::f vs,vs.map g,vs[0].x.raw)";
    let types = &[("a::f", "list {x: U, y: int} -> list (int, int)")];
    check(src, types, &["([(18, 18)], [(108, 108)], 7)"]);
    let private = src.replace("cast(x:U): int = x.raw + 100\n", "");
    check(
        &private.replace(",vs.map g", ""),
        types,
        &["([(18, 18)], 7)"],
    );
    let err = Prelude::standard()
        .unwrap()
        .compile_script(private.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[path = "script_casts/construction.rs"]
mod construction;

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
fn a_mixed_literal_keeps_its_union_in_either_order_until_constrained() {
    let setup = format!("{RULES}\nmy u = user_id {{raw:7}}\n{MIXED}");
    for (items, values, ints, users) in [
        (
            "[u,1]",
            "[user_id { raw: 7 }, 1]",
            "[7, 1]",
            "[user_id { raw: 7 }, user_id { raw: 1 }]",
        ),
        (
            "[1,u]",
            "[1, user_id { raw: 7 }]",
            "[1, 7]",
            "[user_id { raw: 1 }, user_id { raw: 7 }]",
        ),
    ] {
        // §6.5. With no target, keep the union. A later invariant
        // demand still casts each element at its construction site.
        check(
            &format!("{setup}our get()={items}\nget()\n{items}"),
            &[("get", "() -> array (int | user_id)")],
            &[values, values],
        );
        check(
            &format!("{setup}my xs={items}\nmy ys:list int=xs\nys\nmy zs:list user_id={items}\nzs"),
            &[],
            &[ints, users],
        );
        check(
            &format!("{setup}our xs={items}\nour y=xs[0]\nxs"),
            &[
                ("xs", "(array | '_a)(int | user_id | '_b)"),
                ("y", "(int | user_id)"),
            ],
            &[values],
        );
        // A unique receiver permits a conversion at the use site.
        // It must not change the values stored in the original list.
        let raw = if items == "[u,1]" { "8" } else { "2" };
        check(
            &format!("{setup}my xs={items}\nxs[0].raw+1\nxs"),
            &[],
            &[raw, values],
        );
        let lib = Prelude::standard().unwrap();
        for use_site in ["xs[0].raw", "my b:bool=xs[0]"] {
            let src = format!(
                "struct user_id {{raw:int}}\nmy u=user_id {{raw:7}}\nmy xs={items}\n{use_site}"
            );
            assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
        }
    }
}

#[test]
fn a_mixed_value_is_refused_where_its_member_is_unknown() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "f true == f false",
        "f true + 1",
        "(f true) 1",
        "case f true:\n    x -> x",
        "my g b =\n    my $x = f b\n    $x\ng true",
    ] {
        let src = format!("{RULES}\nmy u = user_id {{raw:7}}\n{MIXED}{body}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

const VEC: &str = "struct vec {x:int} with:
    our a.plus(n:int) = a.x + n
    our a.two (n:int) (m:int) = a.x + n * m
    our a.both(b:vec) = vec {x:a.x + b.x}
    our a.app(f:int->int) = f a.x
    our a.len = a.x
    our a.infer n = n + 1
my v = vec {x:100}
cast(x:user_id): vec = vec {x:x.raw}
cast(x:int): vec = vec {x:x}
";

const SIZE: &str = "role Size 'a:
    our a.size: int
    our a.more: int -> int
impl Size int:
    our a.size = a * 10
    our a.more n = a + n
";

#[test]
fn an_argument_of_a_method_enters_its_declared_type() {
    for (body, expected) in [
        ("(v.plus u, v.plus(u), v.plus 7)", "(107, 107, 107)"),
        ("(v.plus (f true), v.plus (f false))", "(107, 101)"),
        ("((v.both 2).x, (v.both u).x)", "(102, 107)"),
        ("(v.two u u, v.two(u)(u), v.two(u, u))", "(149, 149, 149)"),
        ("v.app (\\n -> user_id {raw:n})", "100"),
        ("my p = v.plus\nmy q = v.two u\n(p u, q u)", "(107, 149)"),
        ("my k p = v.plus p\n(k u, k 3)", "(107, 103)"),
        ("(v.plus 1).add u", "108"),
    ] {
        mixed(&format!("{VEC}{body}"), expected);
    }
    mixed(&format!("{SIZE}(5.more u, 5.more (f true))"), "(12, 12)");
    results(
        "struct holder {f:int->int}\nmy h = holder {f:\\n -> n + 1}\nh.f u",
        "8",
    );
}

#[test]
fn a_known_receiver_fixes_the_other_operand_of_an_arithmetic_method() {
    for (body, expected) in [
        ("(2.add u, 10.sub u, 7.eq u)", "(9, 3, true)"),
        ("(2.add (f true), 2.add (f false))", "(9, 3)"),
        ("(1.add (2.add u), (1.add 2).add u)", "(10, 10)"),
        // A numeric width needs no rule and keeps the usual join.
        ("1.add 2.5", "3.5"),
    ] {
        mixed(body, expected);
    }
}

#[test]
fn an_argument_is_not_converted_without_a_declared_type() {
    for body in [
        "v.infer u",
        "my k x = 5.add x\nk u",
        "my k p = p.add u\nk 5",
        "u.add 2",
        "2.5.mul u",
        "v + 1",
        "2 + u",
    ] {
        refused(&format!("{VEC}{body}"));
    }
}

#[test]
fn a_union_receiver_enters_the_only_type_with_the_method() {
    for (body, expected) in [
        ("my x = f true\n(x.add 2, x.eq 7)", "(9, true)"),
        ("((f true).size, (f false).size)", "(70, 10)"),
        ("((f true).more 2, (f true).more u)", "(9, 14)"),
        ("my p = (f true).more\np u", "14"),
        ("((f true).add 2).add (f true)", "16"),
        (
            "my k b = (if b: u else: 1).size\n(k true, k false)",
            "(70, 10)",
        ),
        ("[true,false].map (\\b -> (f b).size)", "[70, 10]"),
        // A field is a candidate in the same way as a method.
        ("((f true).raw, (f false).raw)", "(7, 1)"),
        // Another selection still computes one of the members.
        (
            "my k b = (if b: u else: 1.add 1).size\n(k true, k false)",
            "(70, 20)",
        ),
        ("my w b = if b: (f true).size else: u\n(w true).add 1", "71"),
    ] {
        mixed(&format!("{SIZE}{body}"), expected);
    }
    let three = format!(
        "{VEC}my g n = if n == 0: v elsif n == 1: u else: 5\n\
         ((g 0).len, (g 1).len, (g 2).len, (g 2).plus u)"
    );
    results(&three, "(100, 7, 5, 12)");
}

#[test]
fn a_union_receiver_needs_a_rule_for_every_other_member() {
    for body in [
        "my g b = if b: \"s\" else: v\n(g true).len",
        "my g n = if n == 0: u elsif n == 1: 1 else: ()\n(g 0).add 1",
    ] {
        let lib = Prelude::standard().unwrap();
        let src = format!("{RULES}\nmy u = user_id {{raw:7}}\n{VEC}{body}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn a_method_of_two_members_is_ambiguous_until_an_annotation_selects_one() {
    let two =
        format!("{MIXED}{SIZE}impl Size user_id:\n    our a.size = 0\n    our a.more n = n\n");
    let src = format!("{RULES}\nmy u = user_id {{raw:7}}\n{two}(f true).size");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::Ambiguous("size".into()));
    let hint = error.unsupported_hint().unwrap();
    assert!(hint.contains("`int | user_id`"), "{hint}");
    results(
        &format!("{two}my a:int = f true\nmy b:user_id = f true\n(a.size, b.size)"),
        "(70, 0)",
    );
}

#[test]
fn a_display_of_a_union_follows_the_value_of_each_member() {
    let two = "impl Display user_id:\n    our a.show = \"id\"\n";
    mixed(
        &format!("{two}((f true).show, (f false).show)"),
        "(\"id\", \"1\")",
    );
    // `derives Debug` does not depend on the rule from `user_id`.
    let shape = "struct dot {x:int} derives Debug\nmy p = dot {x:3}\n\
                 cast(d:dot): int = d.x\nenum e = a | b int\n";
    for (value, expected) in [
        ("p", "dot { x: 3 }"),
        ("e::b 1", "e::b 1"),
        ("e::a", "e::a"),
        ("opt::just 1", "opt::just 1"),
        ("[1,2]", "[1, 2]"),
        ("(1,2)", "(1, 2)"),
    ] {
        let body = format!(
            "{shape}my g b = if b: {value} else: 2\nmy k x = x.debug\n\
             ((g true).debug, (g false).debug, k (g true))"
        );
        results(&body, &format!("(\"{expected}\", \"2\", \"{expected}\")"));
    }
    // The only member with a debug form receives the others.
    mixed("((f true).debug, (f false).debug)", "(\"7\", \"1\")");
}

#[test]
fn a_union_without_a_display_of_every_member_is_refused() {
    for body in [
        "my g b = if b: raw {n:1} else: 2\n(g true).show",
        "my g b = if b: raw {n:1} else: 2\n(g true).debug",
        "my g b = if b: (\\x -> x) else: 2\n(g true).debug",
    ] {
        let lib = Prelude::standard().unwrap();
        let src = format!("struct raw {{n:int}}\n{body}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

const JOIN: &str = "struct user_id {raw:int}
cast(x:user_id): int = x.raw
my c = false
my u = user_id {raw:7}
my x = if c: 1 else: u
";

/// Names under a warning, in source order. A warning never refuses the file.
fn warned(source: &str) -> Vec<String> {
    let script = Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    script
        .warnings()
        .iter()
        .map(|w| source[w.range.clone()].to_owned())
        .collect()
}

fn after_join(body: &str, names: &[&str]) {
    let source = format!("{JOIN}{body}\n");
    assert_eq!(warned(&source), names, "{source}");
}

#[test]
fn a_join_without_an_expected_type_is_reported_once_where_it_starts() {
    let source = format!("{JOIN}my y = x\n");
    let lib = Prelude::standard().unwrap();
    let script = lib.compile_script(source.clone().into()).unwrap();
    let [warning] = script.warnings() else {
        panic!("{:?}", script.warnings())
    };
    assert_eq!(&source[warning.range.clone()], "x");
    assert_eq!(
        warning.message,
        "`x` can be int or user_id, and no use expects one of them"
    );
    for body in [
        "0.say",
        "my y = x\nmy z = x",
        "my y = x\nmy z = y",
        "my id v = v\nmy y = id x",
        "my y = if c: x else: 3",
    ] {
        after_join(body, &["x"]);
    }
}

#[test]
fn a_name_that_reaches_an_expected_type_is_not_reported() {
    // The example of §6.5: only `y` stays undecided.
    after_join("my n:int = x\nmy y = x", &["y"]);
    for body in [
        "my n:int = x",
        "my y = x\nmy n:int = y",
        "my g(v:int) = v + 1\n(g x).say",
        "my g v: int = v\n(g x).say",
        "my g v = {my n:int = v; n}\n(g x).say",
        "my id v = v\nmy y = id x\nmy n:int = y",
        "my y = if c: x else: 3\nmy n:int = y",
        "my (a, b):(int, int) = (x, 2)",
        "my f a = x\nmy n:int = f 1",
        "for i in [1, 2]: {my n:int = x; n.say}",
    ] {
        after_join(body, &[]);
    }
}

#[test]
fn only_types_related_by_a_rule_are_ambiguous() {
    for value in ["\"text\"", "2.5", "opt::just 1"] {
        let source = format!(
            "struct user_id {{raw:int}}\ncast(x:user_id): int = x.raw\n\
             my c = true\nmy x = if c: 1 else: {value}\nmy y = x\n"
        );
        assert!(warned(&source).is_empty(), "{source}");
    }
    let source = "struct user_id {raw:int}\nmy c = true\n\
                  my x = if c: 1 else: user_id {raw:2}\nmy y = x\n";
    assert!(warned(source).is_empty());
}

#[test]
fn a_local_name_is_reported_like_a_name_of_the_file() {
    let local = |body: &str| {
        let source = format!(
            "struct user_id {{raw:int}}\ncast(x:user_id): int = x.raw\n\
             my u = user_id {{raw:7}}\nmy f c = {{\n    my x = if c: 1 else: u\n{body}}}\n\
             (f true).say\n"
        );
        warned(&source)
    };
    assert_eq!(local("    my n:int = x\n    my y = x\n    n\n"), ["y"]);
    assert_eq!(local("    my y = x\n    3\n"), ["x"]);
    assert!(local("    my n:int = x\n    n\n").is_empty());
    assert!(local("    my g a = {my n:int = x; n}\n    g 1\n").is_empty());
    // An inner name of the same spelling has its own uses.
    after_join(
        "my n:int = x\nmy r = {\n    my x = if c: 2 else: u\n    1\n}",
        &["x"],
    );
}

#[test]
fn a_member_that_converts_the_receiver_decides_its_type() {
    after_join("x.say", &[]);
    // Here each member is displayed by itself and nothing is converted.
    let shown = "impl Display user_id:\n    our a.show = \"id\"\n";
    after_join(&format!("{shown}x.say"), &["x"]);
    after_join(&format!("{shown}my f a = x.say\nf 1"), &["x"]);
}

#[test]
fn a_value_that_leaves_the_visible_uses_is_not_reported() {
    for body in [
        "our y = x",
        "my t = (x, 1)",
        "my t = [x]",
        "my o = opt::just x",
        "my f = \\a -> x",
    ] {
        after_join(body, &[]);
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
