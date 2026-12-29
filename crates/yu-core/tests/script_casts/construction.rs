//! §6.5. A pending invariant parameter owns boundaries at construction.
//! A sealed value never acquires a conversion of its contents.
use super::*;

#[test]
fn a_later_expectation_reaches_each_original_element() {
    for (body, want) in [
        ("my xs = [u]\nmy ys:list int = xs\nys", "[7]"),
        (
            "my xs = [1]\nmy alias = xs\nmy ys:list user_id = alias\nys[0].raw",
            "1",
        ),
        ("my ys:(list int,int) = ([u],1)\nys", "([7], 1)"),
        (
            "my c:opt (list int) = opt::just [u]\ncase c: opt::just ns -> ns, opt::nil -> []",
            "[7]",
        ),
        (
            "enum t 'a:\n    leaf\n    node 'a (t 'a)\nmy c:t int = t::node u t::leaf\ncase c: t::node x _ -> x, t::leaf -> 0",
            "7",
        ),
        (
            "enum t 'a:\n    n\n    many (list 'a)\nmy c:t int = t::many [u]\ncase c: t::many ns -> ns, t::n -> []",
            "[7]",
        ),
    ] {
        results(body, want);
    }
}

#[test]
fn each_branch_must_enter_the_same_expected_type() {
    // A one-way cast is sufficient, even when the expectation first
    // reaches an alias of a list containing both alternatives.
    check(
        r#"struct user_id {raw:int}
cast(x:user_id): int = x.raw
my f b = if b: user_id {raw:7} else: 1
my xs = [f true, f false]
my alias = xs
my ys:list int = alias
ys"#,
        &[],
        &["[7, 1]"],
    );
    mixed("my xs:list int = [f true, f false]\nxs", "[7, 1]");
    mixed(
        "my xs:list user_id = [f true, f false]\n(xs[0].raw, xs[1].raw)",
        "(7, 1)",
    );
    refused("my f b = if b: u else: false\nmy xs:list int = [f true]");
}

#[test]
fn a_closed_argument_cannot_be_changed_through_an_alias_or_a_second_use() {
    for body in [
        "my xs:list int = [1]\nmy ys:list user_id = xs",
        "my xs:list user_id = [u]\nmy ys:list int = xs",
        "my xs = [1]\nmy alias = xs\nmy a:list int = xs\nmy b:list user_id = alias",
        "my xs:list user_id = [u]\nmy ys:(int,list int) = (1,xs)",
        "enum t 'a:\n    leaf\n    node 'a (t 'a)\nmy a:t user_id = t::node u t::leaf\nmy b:t int = a",
    ] {
        refused(body);
    }
}

#[test]
fn lookahead_links_uses_and_leaves_independent_names_alone() {
    for (body, want) in [
        (
            "my take(xs:list user_id) = xs[0].raw\nmy v = [4]\ntake v",
            "4",
        ),
        ("my take(xs:list user_id) = xs[0].raw\ntake([2])", "2"),
        ("my build (x:int):list user_id = [x]\n(build 3)[0].raw", "3"),
        (
            "type ids = list user_id\nmy xs = [2]\nmy ys:ids = xs\nys[0].raw",
            "2",
        ),
        (
            "my identity x = x\nmy xs = [3]\nmy alias = identity xs\nmy ys:list user_id = alias\nys[0].raw",
            "3",
        ),
        (
            "my xs = [2]\nmy get () =\n    my xs = [u]\n    my ys:list int = xs\n    ys[0]\nmy zs:list user_id = xs\n(get(), zs[0].raw)",
            "(7, 2)",
        ),
        (
            "my xs = [3]\nmy read () = xs[0]\nmy ys:list user_id = xs\nread().raw",
            "3",
        ),
        (
            "my a = [1]\nmy b = [u]\nmy x:list user_id = a\nmy y:list int = b\n(x[0].raw,y)",
            "(1, [7])",
        ),
        (
            "my empty = []\nmy a:list int = empty\nmy b:list user_id = empty\n(a,b)",
            "([], [])",
        ),
        ("my v = [u]\nv[0].raw", "7"),
    ] {
        results(body, want);
    }
}

#[test]
fn a_later_use_of_either_input_can_fix_the_shared_element_type() {
    for name in ["b", "a", "both"] {
        let src = format!(
            "{RULES}\nmy a=[1]\nmy b=[2]\nmy both=a+b\nmy fixed:list user_id={name}\n(both[0].raw,both[1].raw)"
        );
        check(&src, &[], &["(1, 2)"]);
    }
    results(
        "my a=[u]\nmy b=[u]\nmy c=[u]\nmy ab=a+b\nmy bc=b+c\nmy alias=c\nmy fixed:list int=alias\nab",
        "[7, 7]",
    );
    refused("my a:list int=[1]\nmy b=[2]\nmy both=a+b\nmy fixed:list user_id=b");
}

#[test]
fn a_branch_or_a_nested_parameter_does_not_erase_the_inner_sites() {
    for (body, want) in [
        ("my xs = [[u]]\nmy ys:list (list int) = xs\nys", "[[7]]"),
        (
            "my xs:list (opt (list int)) = [just [u]]\ncase xs[0]: just ns -> ns, nil -> []",
            "[7]",
        ),
        (
            "struct info 'a {key:'a,seq:list 'a}\nmy w = info {key:u,seq:[u]}\nmy v:info int = w\n(v.key,v.seq)",
            "(7, [7])",
        ),
        (
            "enum t 'a:\n    leaf\n    node 'a (t 'a)\nmy x:t int = t::node(u,t::leaf)\ncase x: t::node v _ -> v, t::leaf -> 0",
            "7",
        ),
        (
            "enum t 'a:\n    leaf\n    node {value:'a,tail:t 'a}\nmy x:t int = t::node {value:u,tail: t::leaf}\ncase x: t::node r -> r.value, t::leaf -> 0",
            "7",
        ),
    ] {
        results(body, want);
    }
    refused("struct wrap 'a {xs:list 'a}\nmy w:wrap user_id = wrap {xs:[u]}\nmy v:wrap int = w");
}

#[test]
fn conversion_never_replays_initializers_or_overrides_numeric_membership() {
    let src = format!(
        r#"{RULES}
my make (n:int) =
    say n
    n
my xs = [make 1, make 2]
say "between"
my ys:list user_id = xs
say ys[1].raw"#
    );
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    let mut output = Vec::new();
    script.run(&mut output, 200).unwrap();
    assert_eq!(output, b"1\n2\nbetween\n2\n");
    check(
        "cast(x:int): float = 123.0\nmy xs:list float = [1]\nxs",
        &[],
        &["[1.0]"],
    );
}

#[test]
fn arrays_keep_their_kind_and_share_one_element_type_with_list_uses() {
    for (body, expected) in [
        (
            "my xs=[1]\nmy ys:list user_id=xs\nmy zs:array user_id=xs\n(ys[0].raw,zs[0].raw)",
            "(1, 1)",
        ),
        (
            "my xs=[u]\nmy ys:array int=xs\nmy zs:list int=xs\n(ys[0],zs[0])",
            "(7, 7)",
        ),
        ("my xs = [u]\nmy ys:list int = xs\nys + ys", "[7, 7]"),
        (
            "my xs = [u]\nmy ys = [xs]\nmy zs:list (list int) = ys\nzs[0][0]",
            "7",
        ),
    ] {
        results(body, expected);
    }
    refused("my xs:array int = [1]\nmy ys:list user_id = xs");
}

#[test]
fn report_the_later_conflict_at_the_use_that_contradicts_the_first() {
    for (first, second) in [("int", "user_id"), ("user_id", "int")] {
        let source = format!("{RULES}\nmy xs=[1]\nmy a:list {first} = xs\nmy b:list {second} = xs");
        let at = source.rfind("xs").unwrap();
        let lib = Prelude::standard().unwrap();
        for error in [
            lib.compile_script(source.clone().into()).err().unwrap(),
            lib.inspect_script(source.clone().into()).err().unwrap(),
        ] {
            assert_eq!(error.range, at..at + 2, "{source}");
            assert_eq!(error.cause, Cause::InconsistentTypes);
        }
    }
}

#[test]
fn recursive_record_children_share_the_construction_type_but_never_rewrite_a_stored_tree() {
    const NODE: &str = "struct twig 'a {value:'a, kids:list (twig 'a)}";
    for (body, expected) in [
        (
            "my x = twig {value:u,kids:[]}\nmy a:twig int = x\nx.value",
            "7",
        ),
        (
            "my x = twig {value:u,kids:[twig {value:3,kids:[]}]}\nmy a:twig int = x\n(x.value,x.kids[0].value)",
            "(7, 3)",
        ),
        (
            "my x = twig {value:4,kids:[]}\nmy a:twig user_id = x\nx.value.raw",
            "4",
        ),
    ] {
        results(&format!("{NODE}\n{body}"), expected);
    }
    results(
        "struct tree 'a {value:'a, tail:opt (tree 'a)}\nmy a=tree {value:u,tail:nil}\nmy b:tree int=a\na.value",
        "7",
    );
    for body in [
        "my a:twig user_id = twig {value:u,kids:[]}\nmy b:twig int = a",
        "my a:twig user_id = twig {value:u,kids:[]}\nmy see (t:twig int) = 1\nsee a",
        "my a:twig int = twig {value:1,kids:[twig {value:false,kids:[]}]}",
    ] {
        refused(&format!("{NODE}\n{body}"));
    }
}

#[test]
fn the_published_type_and_unused_function_bodies_see_the_same_storage() {
    check(
        &format!("{RULES}\npub xs = [1]\nmy alias = xs\npub ys:list user_id = alias\nxs[0].raw"),
        &[("xs", "(array | '_a)(user_id)"), ("ys", "list (user_id)")],
        &["1"],
    );
    for (body, expected) in [
        ("my xs=[u]\nmy ys:list int=[1]\nxs + ys", "[7, 1]"),
        ("my xs=[u]\nmy take (ys:list int) = ys\ntake xs", "[7]"),
        (
            "my xs=[1,u]\nmy get (v:list user_id) = v[0].raw\nget xs",
            "1",
        ),
        (
            "my f () =\n    my xs=[u]\n    my ys:list int=xs\n    ys[0]+1\n1",
            "1",
        ),
    ] {
        results(body, expected);
    }
    refused("my xs=[u]\nmy n=xs[0].raw\nmy ys:list int=xs");
    let bad = format!(
        "{RULES}\nmy f () =\n    my xs=[user_id {{raw:7}}]\n    my ys:list int=xs\n    ys[0].raw\n1"
    );
    let lib = Prelude::standard().unwrap();
    for e in [
        lib.inspect_script(bad.clone().into()).err().unwrap(),
        lib.compile_script(bad.clone().into()).err().unwrap(),
    ] {
        assert_eq!(e.cause, Cause::Unknown("raw".into()));
        assert_eq!(&bad[e.range], ".raw");
    }
}

#[test]
fn a_conversion_supplies_the_closed_parameter_in_the_original_public_type() {
    for (declaration, value, ty) in [
        (
            "struct twig 'a {value:'a,kids:list (twig 'a)}",
            "twig {value:u,kids:[twig {value:u,kids:[]}]}",
            "twig int",
        ),
        (
            "struct info 'a {key:'a,seq:list 'a}",
            "info {key:u,seq:[u]}",
            "info int",
        ),
        (
            "enum t 'a:\n    leaf\n    node 'a (t 'a)",
            "t::node u t::leaf",
            "t int",
        ),
    ] {
        check(
            &format!("{RULES}\nmy u=user_id {{raw:7}}\n{declaration}\npub x={value}\npub y:{ty}=x"),
            &[("x", ty), ("y", ty)],
            &[],
        );
    }
}

#[test]
fn an_unrelated_whole_value_rule_preserves_nested_element_boundaries() {
    let list = "cast(x:list 'a): int = 99";
    for (body, expected) in [
        ("my xs:list (list int) = [[u]]\nxs", "[[7]]"),
        (
            "my xs = [[[u]]]\nmy ys:list (list (list int))=xs\nys",
            "[[[7]]]",
        ),
        (
            "my xs=([[u]],[2])\nmy ys:(list (list int),list int)=xs\nys",
            "([[7]], [2])",
        ),
        ("my xs:list int=[[1],[2]]\nxs", "[99, 99]"),
        (
            "enum t 'a:\n    leaf\n    node 'a (t 'a)\ncast(x:t 'a): int = 1\nmy v=[t::node u t::leaf]\nmy vs:list (t int)=v\ncase vs[0]: t::node x _ -> x, t::leaf -> 0",
            "7",
        ),
    ] {
        results(&format!("{list}\n{body}"), expected);
    }
    refused(&format!(
        "{list}\nmy x:list user_id=[u]\nmy xs=[x]\nmy ys:list (list int)=xs"
    ));
}

#[test]
fn local_functions_keep_their_own_construction_sites() {
    for body in [
        "my top (n:int) =
    my local (m:int) =
        my xs = [m]
        my alias = xs
        my ys:list user_id = alias
        ys[0].raw
    local n
top 42",
        "my top (n:int) =
    my local () =
        my xs = [n]
        my ys:list user_id = xs
        ys[0].raw
    local()
top 42",
    ] {
        results(body, "42");
    }
}

#[test]
fn a_reader_can_fix_a_pending_tree_payload_but_cannot_convert_a_stored_list() {
    const TREE: &str = "enum t 'a:
    leaf
    node 'a (t 'a)
my f (xs:list (t int)) = xs";
    for body in [
        "my xs=[t::node u t::leaf]\nmy ys=f xs\ncase xs[0]: t::node x _ -> x, t::leaf -> 0",
        "case (f [t::node u t::leaf])[0]: t::node x _ -> x, t::leaf -> 0",
    ] {
        results(&format!("{TREE}\n{body}"), "7");
    }
    refused(&format!(
        "{TREE}\nmy xs:list (t user_id)=[t::node u t::leaf]\nmy ys=f xs"
    ));
}

#[test]
fn storage_restricts_record_arguments_even_with_no_cast_declarations() {
    const TYPES: &str = "struct twig 'a {value:'a,kids:list (twig 'a)}
struct bag 'a {items:list 'a}
my ignore (xs:list (twig int)) = 2
my forward xs = ignore xs
my read (b:bag int) = b.items";
    let lib = Prelude::standard().unwrap();
    for rules in ["", RULES] {
        let header = format!("{rules}\n{TYPES}");
        check(
            &format!("{header}\nforward [twig {{value:7,kids:[]}}]\nread (bag {{items:[1]}})"),
            &[],
            &["2", "[1]"],
        );
        for body in [
            "forward [twig {value:true,kids:[]}]",
            "my v:list (twig int) = [twig {value:7,kids:[twig {value:false,kids:[]}]}]",
            "my unused () = read (bag {items:[false]})",
        ] {
            let src = format!("{header}\n{body}");
            for error in [
                lib.inspect_script(src.clone().into()).err().expect(&src),
                lib.compile_script(src.clone().into()).err().expect(&src),
            ] {
                assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
            }
        }
    }
}
