#![cfg(feature = "syntax")]
//! §3b.6. An arm handles a successful choice once, including its guard.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let mut out = Vec::new();
    let roots = compile(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut out, 100)
        .unwrap();
    (roots, String::from_utf8(out).unwrap())
}

#[test]
fn a_constructor_dispatch_can_join_an_opaque_payload_with_a_plain_fallback() {
    let src = "my $x:any = (7,true)
my f b =
    my q = if b: just 7 else: nil
    case q:
        just n -> {say n; $x}
        nil -> {say 0; 4}
(f true,f false)";
    let (roots, out) = run(src);
    assert_eq!(roots, ["((7, true), 4)"]);
    assert_eq!(out, "7\n0\n");
    assert!(compile(&format!("{src}\nf true + 1")).is_err());

    let src = "my xs:list any = [(7,true),false]
my f b =
    my q = if b: just 7 else: nil
    case q: just _ -> xs[0], nil -> just 4
(f true,f false)";
    assert_eq!(run(src).0, ["((7, true), opt::just 4)"]);
}

#[test]
fn annotated_list_rest_preserves_coverage_and_binding_paths() {
    for (source, cause) in [
        (
            "pub f(xs:list int)=case xs: [rs,..rs:list int]->0,_->1\n42",
            Cause::Duplicate("rs".into()),
        ),
        (
            "pub f(xs:list int)=case xs: [x,..rs:list int] | [..other:list int,x] ->x,_->0\n42",
            Cause::AlternativeBindings,
        ),
        (
            "pub f(xs:list int)=case xs: [x,..rs:list int]->rs\n42",
            Cause::NonExhaustiveCase,
        ),
        (
            "pub f(xs:list int)=case xs: [..rs:list int] if true ->rs\n42",
            Cause::NonExhaustiveCase,
        ),
    ] {
        let issue = compile(source).err().expect(source);
        assert_eq!(issue.cause, cause, "{source}");
    }
}

#[test]
fn annotated_list_rest_respects_structure_names_in_scope() {
    for src in [
        "struct int {b:bool}\ncase [1]: [..rs:list int]->rs",
        "mod m:\n    struct str {n:int}\n    pub f()=case [\"a\"]: [..rs:list str]->rs\nm::f()",
        "mod m:\n    struct list 'a {v:'a}\n    pub f()=case [1]: [..rs:list int]->rs\nm::f()",
    ] {
        let issue = compile(src).err().expect(src);
        assert_eq!(
            issue.cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::TypeExpression),
            "{src}"
        );
    }
    assert_eq!(
        run("type count=int\ncase [1]: [..rs:list count]->rs").0,
        ["[1]"]
    );
    assert_eq!(
        run("struct str {n:int}\ncase [\"a\"]: [..rs:list std::text::str::str]->rs").0,
        ["[\"a\"]"]
    );
}

#[test]
fn a_guard_observes_the_first_success_only() {
    let src = "case ({say 9;1},2): (x,_) | (_,x) if {say x; x == 2} -> x, _ -> 0";
    let (roots, out) = run(src);
    assert_eq!(roots, ["0"]);
    assert_eq!(out, "9\n1\n");
    assert_eq!(run("case (0,42): (x,0) | (0,x) -> x, _ -> 0").0, ["42"]);
    assert_eq!(
        run("case (3,2): (1 | 2 | 3 as a,b) -> a+b, _ -> 0").0,
        ["5"]
    );
    assert_eq!(
        run("case (0,3): (x,_) | (_,x) as a -> (x,a)").0,
        ["(0, (0, 3))"]
    );
}

#[test]
fn scalar_choices_share_the_input_and_keep_range_coverage() {
    for src in [
        "case 2: 1 | 2 -> 42, _ -> 0",
        "case 1: 1 | 2 as x -> x+41, _ -> 0",
        "case 2: 1..3 as x -> x+40, _ -> 0",
        "case 2: (1 as x) | (2 as x) -> x+40, _ -> 0",
        "case 42: (..0 | 1..) as x -> x",
        "case true: false | true -> 42",
        "case 'n 10: 0 | 1 -> 42, x -> 'n.again (x-1)",
    ] {
        assert_eq!(run(src).0, ["42"]);
    }
    for src in [
        "case 1: 1 | 2 -> 7",
        "case 1: ..0 | 1.. if true -> 1",
        "case (1,2): (x,0) | (0,x) -> x",
    ] {
        assert_eq!(compile(src).err().unwrap().cause, Cause::NonExhaustiveCase);
    }
}

#[test]
fn ordinary_case_choice_names_are_checked_before_a_function_is_called() {
    let lib = Prelude::standard().unwrap();
    for (pattern, call) in [
        ("(y, _) | (_, z)", "pick((1,2))"),
        ("(y, 0) | (1, z)", "pick((7,0))"),
        ("{y} | {z}", "pick({y:7,})"),
        ("y | z", "pick(7)"),
    ] {
        for tail in ["0", call] {
            let source = format!("pub pick x = case x:\n    {pattern} -> 1\n    _ -> 9\n{tail}");
            let start = source.find(pattern).unwrap();
            for issue in [
                compile(&source).err().unwrap(),
                lib.inspect_script(source.clone().into()).err().unwrap(),
            ] {
                assert_eq!(issue.cause, Cause::AlternativeBindings, "{source}");
                assert_eq!(issue.range, start..start + pattern.len());
            }
        }
    }
    for pattern in ["(y,y) | (_,y)", "(y,_) | (y,y)", "((y,_) as y) | (y,_)"] {
        let source = format!("pub pick x = case x:\n    {pattern} -> 1\n    _ -> 9\n0");
        assert_eq!(
            compile(&source).err().unwrap().cause,
            Cause::Duplicate("y".into()),
            "{source}"
        );
    }
}

#[test]
fn checking_a_choice_keeps_the_first_bindings_in_its_guard() {
    let src = r#"pub pick x = case x:
    (y, _) | (_, y) if {say y; y > 0} -> y
    _ -> 9
pick((-1,2))
pick((3,0))"#;
    let (roots, out) = run(src);
    assert_eq!(roots, ["9", "3"]);
    assert_eq!(out, "-1\n3\n");

    let src = r#"pub record x = case x:
    {y} | {other:y} -> y
    _ -> 9
pub wildcard x = case x:
    (_, 0) | (0, _) -> 1
    _ -> 9
(record({other:2,}), wildcard((3,4)))"#;
    assert_eq!(run(src).0, ["(2, 9)"]);
}

#[test]
fn nested_choice_names_are_checked_in_dormant_functions_and_returned_lambdas() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "pub f x = case x:\n    ((y | z), _) -> 1\n    _ -> 9",
        "pub f () = \\x -> case x:\n    ((y | z), _) -> 1\n    _ -> 9",
        "pub f x = case x:\n    {point:(y | z), n} -> n\n    _ -> 9",
    ] {
        let source = format!("{body}\n0");
        let expected = source.find("y | z").unwrap();
        for issue in [
            compile(&source).err().unwrap(),
            lib.inspect_script(source.clone().into()).err().unwrap(),
        ] {
            assert_eq!(issue.cause, Cause::AlternativeBindings, "{source}");
            assert_eq!(issue.range, expected..expected + "y | z".len());
        }
    }
    let called = "pub f x = case x:\n    ((y | z), _) -> 1\n    _ -> 9\nf((7,0))";
    assert_eq!(
        compile(called).err().unwrap().cause,
        Cause::AlternativeBindings
    );

    let valid = r#"pub tuple_choice x = case x:
    (((y, 0) | (0, y)), n) if {say y; y > 0} -> y + n
    _ -> 9
pub record_choice x = case x:
    {point:(y | y), z} -> y + z
    _ -> 9
tuple_choice(((0,5),2))
tuple_choice(((-1,0),2))
record_choice({point:7,z:5})"#;
    let (roots, out) = run(valid);
    assert_eq!(roots, ["7", "9", "12"]);
    assert_eq!(out, "5\n-1\n");
}

#[test]
fn case_aliases_cannot_rebind_a_name_even_in_an_unused_function() {
    let lib = Prelude::standard().unwrap();
    for arm in ["x as x", "(x) as x", "_ as x as x"] {
        let head = arm.find(['x', '_']).unwrap();
        let body = format!("pub f n = case n: {arm} -> 1");
        let start = body.find(": ").unwrap() + 2 + head;
        for tail in ["0", "f 7"] {
            let source = format!("{body}\n{tail}");
            for issue in [
                compile(&source).err().unwrap(),
                lib.inspect_script(source.clone().into()).err().unwrap(),
            ] {
                assert_eq!(issue.cause, Cause::Duplicate("x".into()), "{source}");
                assert_eq!(issue.range, start..start + 1, "{source}");
            }
        }
    }
    let passed = r#"pub f n = case n:
    (x | x) as y if {say y; y > 0} -> x
    _ -> 9
f 7
f (-1)"#;
    let (roots, stdout) = run(passed);
    assert_eq!(roots, ["7", "9"]);
    assert_eq!(stdout, "7\n-1\n");
}

#[test]
fn list_choice_names_are_checked_without_invoking_the_function() {
    let lib = Prelude::standard().unwrap();
    for (arm, value) in [
        ("[(y | z)]", "[7]"),
        ("[..tail, (y | z)]", "[6,7]"),
        ("[..(y | z)]", "[6,7]"),
        ("[((y | z), _)]", "[(7,0)]"),
        ("([(y | z)], _)", "([7],0)"),
        ("(_, ([..(y | z)], _))", "(0,([7],8))"),
        ("{xs:([(y | z)], _)}", "{xs:([7],0)}"),
    ] {
        let body = format!("pub f x = case x:\n    {arm} -> 1\n    _ -> 9");
        let start = body.find("y | z").unwrap();
        for tail in ["0".to_owned(), format!("f({value})")] {
            let source = format!("{body}\n{tail}");
            for issue in [
                compile(&source).err().unwrap(),
                lib.inspect_script(source.clone().into()).err().unwrap(),
            ] {
                assert_eq!(issue.cause, Cause::AlternativeBindings, "{source}");
                assert_eq!(issue.range, start..start + "y | z".len());
            }
        }
    }

    let source = r#"pub f x = case x:
    [(y | y)] if {say y; y > 0} -> y
    [y,..] -> 4
    _ -> 9
f([5])
f([-1])
f([1,2])"#;
    let (roots, stdout) = run(source);
    assert_eq!(roots, ["5", "4", "4"]);
    assert_eq!(stdout, "5\n-1\n");
}

#[test]
fn projected_list_choices_use_the_first_match_and_one_guard() {
    let (roots, output) = run(r#"our pick(p:(list int,int))=case p:
    (([x,..rs] | [..rs,x]),k) if {say (x,rs); x==k} -> 10+x
    _ -> 0
pick ([2,3],3)
pick ([],7)
pick ([2,3],2)
case ([7], 0): ([(x | x)], k) -> x+k, _ -> 0
case ([2,3], 4): (([x] | [x,..]) as xs, y) -> (x,xs,y), _ -> (0,[],0)"#);
    assert_eq!(roots, ["0", "0", "12", "7", "(2, [2, 3], 4)"]);
    assert_eq!(output, "(2, [3])\n(2, [3])\n");

    for src in [
        "pub f x=case x: {xs:[(y | z)]} -> 1, _ -> 9\n0",
        "pub f x=case x: (([x] | []), _) -> 1, _ -> 9\n0",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::AlternativeBindings,
            "{src}"
        );
    }
}

#[test]
fn a_known_empty_projection_does_not_erase_other_widths_from_coverage() {
    let (roots, output) = run(r#"our f p=case p:
    (([] | [true,..]), true) -> 1
    ([false,..], true) -> {say "false head"; 0}
    (_, false) -> 2
f ([],true)
f ([],false)
f ([false],true)
case {xs:[],ok:true}:
    {xs:[],ok:true} -> 3
    {xs:[_,..],ok:true} -> 4
    {xs:_,ok:false} -> 5
case [[]]: [[],..] -> 6, [[_,..],..] -> 7, [] -> 8"#);
    assert_eq!(roots, ["1", "2", "0", "3", "6"]);
    assert_eq!(output, "false head\n");

    for src in [
        "case ([],true): ([],true) -> 1, ([true,..],true) -> 2, (_,false) -> 0",
        "case ([],true): ([],_) -> 1, ([_,..],_) if true -> 2",
        "case ([],true): ([],_) -> 1, ([{x},..],_) -> 2",
        "case ([],{}): ([],_) -> 1, ([_,..],{x}) -> 2",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::NonExhaustiveCase,
            "{src}"
        );
    }
}

#[test]
fn projected_list_coverage_keeps_lengths_fields_and_siblings_together() {
    let (roots, _) = run(
        r#"our f (r:{xs:list {w:int},n:int})=case r: {xs:([{w:_},..] | []),n} -> n
f {xs:[{w:12,}],n:3}
case ([false],true): (([true,..] | [false,..]),x) -> x, ([],_) -> false
case {xs:[2,4],k:3}: {xs:([x] | [x,..]),k} -> x+k, {xs:[],k} -> k"#,
    );
    assert_eq!(roots, ["3", "true", "5"]);
    for src in [
        "our f (r:{xs:list {w?:int},n:int})=case r: {xs:([{w:_},..] | []),n} -> n",
        "our f (r:(list {w?:int},int))=case r: (([{w:_},..] | [_,_,..]),n) -> 1, ([],n) -> 2",
        "our f p=case p: (([] | [true,..]),true) -> 1, (([] | [false,..]),false) -> 2",
        "our f p=case p: (([] | [_,..]),_) if true -> 1",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::NonExhaustiveCase,
            "{src}"
        );
    }
}

#[test]
fn independent_list_choices_share_the_remaining_tuple_columns() {
    let input = ["[2]"; 32].join(",");
    let pattern = ["([] | [_,..])"; 32].join(",");
    let src = format!("case ({input}): ({pattern}) -> 42");
    assert_eq!(run(&src).0, ["42"]);
}

#[test]
fn list_patterns_in_record_fields_respect_presence_length_and_guards() {
    let src = r#"our take(r:{xs?:list int}) = case r:
    {xs:[x,..] = {say "default"; [4]}} -> x
    _ -> 0
(take {xs:[2,3],},take {xs:[],},take {})
case {xs:[2,3],}: {xs:[a,b]} if a>3 -> b, {xs:[a,..]} -> a, _ -> 0
case {xs:[2],}: {xs:[a,b],q:t={say a;a+b}} -> t, _ -> 0
case {xs:[2,3],}: {xs:[x,..ys] as all} -> (x,ys,all), _ -> (0,[],[])"#;
    let (roots, output) = run(src);
    assert_eq!(roots, ["(2, 0, 4)", "2", "0", "(2, [3], [2, 3])"]);
    assert_eq!(output, "default\n");
    for bad in [
        "our f (r:{xs:int}) = case r: {xs:[x,..]} -> x, _ -> 0",
        "our f (r:{xs:list int}) = case r: {xs:[x,..]} -> if x: 1 else: 0, _ -> 0",
        "our f (r:{xs:list int}) = case r: {xs:[x,..]} -> x",
    ] {
        assert!(compile(bad).is_err(), "{bad}");
    }
}

#[test]
fn list_coverage_uses_required_fields_after_index_and_field_selection() {
    let src = r#"our pick(p:list {items:list {ok:bool,n:int}}) =
    case p[0].items:
        [] -> 0
        [{ok:true,n},..] -> n
        [{ok:false,n},..] -> -1
pick [{items:[],}]
pick [{items:[{ok:true,n:8}],}]
pick [{items:[{ok:false,n:9}],}]"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [(
            "pick".into(),
            Some("list {items: list {n: int, ok: bool}} -> int".into())
        )]
    );
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["0", "8", "-1"]);
    assert_eq!(run("case [{n:3,}]: [] -> 0, [..,{n}] -> n").0, ["3"]);
    let write = r#"my $p:list {y:list {n:any,w:int}}=[{y:[],}]
{&p[0].y=[{n:true,w:7}]; case $p[0].y: [] -> 0, [{w,.._},..] -> w}"#;
    assert_eq!(run(write).0, ["7"]);
}

#[test]
fn a_list_arm_cannot_assume_field_presence_or_a_successful_guard() {
    for src in [
        "our f (xs:list {w?:int})=case xs: [] -> 0, [{w},..] -> w",
        "our f xs=case xs: [] -> 0, [{w},..] -> w",
        "our f (p:{xs:array {w?:bool}})=case p.xs: [] -> true, [..,{w}] -> w",
        "our f (xs:list {w:bool})=case xs: [] -> 0, [{w:true},..] if true -> 1, [{w:false},..] -> 2",
        "our f (xs:list {w:bool})=case xs: [] -> 0, [{w:true},..] -> 1, [..,{w:false}] -> 2",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::NonExhaustiveCase,
            "{src}"
        );
    }
}

#[test]
fn ordinary_list_patterns_bind_the_original_value() {
    let source = r#"my eval n = {say n; n}
case (eval [1,2]):
    ([head,_] as full) -> (head,full[1])
    _ -> (0,0)
case (eval [9]):
    ([head,_]) as full if {say 99; head==9} -> (head,full[1])
    _ -> (9,0)
pub pick(n: list int) = case n:
    [] as full -> full
    ([head,..tail] as full) as also if {say head; head>0} ->
        [head,full[1],tail[0],also[1]]
    other -> other
pick []
pick [7,8]
pick [-1,2]"#;
    let (roots, stdout) = run(source);
    assert_eq!(roots, ["(1, 2)", "(9, 0)", "[]", "[7, 8, 8, 8]", "[-1, 2]"]);
    assert_eq!(stdout, "[1, 2]\n[9]\n7\n-1\n");
}

#[test]
fn list_alternatives_do_not_read_uninitialized_rest_bindings_on_total_miss() {
    let source = r#"pub f(xs:list int)=case xs:
    [x,..rs] | [..rs,x] if {say rs;false} -> 9
    _ -> 7
f [3,4,5]
f []
f [3]
f []"#;
    let (roots, stdout) = run(source);
    assert_eq!(roots, ["7", "7", "7", "7"]);
    assert_eq!(stdout, "[4, 5]\n[]\n");

    for (source, cause) in [
        (
            "pub f(xs:list int)=case xs: [x,..rs] | [..other,x]->x,_->0\n42",
            Cause::AlternativeBindings,
        ),
        (
            "pub f(xs:list int)=case xs: [x,..rs] | [..rs,x]->rs\n42",
            Cause::NonExhaustiveCase,
        ),
        (
            "pub f(xs:list int)=case xs: []->0,[x,..rs] | [..rs,x] if true ->x\n42",
            Cause::NonExhaustiveCase,
        ),
    ] {
        let issue = compile(source).err().expect(source);
        assert_eq!(issue.cause, cause, "{source}");
    }
}

#[test]
fn list_alternatives_commit_before_the_guard() {
    let source = r#"pub pick(n: list int) = case n:
    [x,_] | [_,x] if {say x; x==2} -> x
    _ -> 0
pub widths(n: list int) = case n:
    [x] | [_,x] -> x
    _ -> 9
pub items(n: list int) = case n:
    [0,x] | [x,0] -> x
    _ -> 9
pub same n = case n:
    ([] | [_,..]) as whole -> whole
pub mixed n = case n:
    ([_,..] as whole) | whole -> whole
case [1,2]: [x,_] | [_,x] if {say x; x==2} -> x, _ -> 0
pick [1,2]
pick [2,1]
pick []
widths [7]
widths [0,8]
widths []
items [1,0]
items [0,8]
items [1,2]
same []
same [3,4]
mixed []
mixed [5,6]"#;
    let (roots, out) = run(source);
    assert_eq!(
        roots,
        [
            "0", "0", "2", "0", "7", "8", "9", "1", "8", "9", "[]", "[3, 4]", "[]", "[5, 6]"
        ]
    );
    assert_eq!(out, "1\n1\n2\n");
}

#[test]
fn list_alternatives_share_an_interface_even_at_disjoint_lengths() {
    let head = "[x] | [_,y]";
    for source in [
        format!("pub f n=case n: {head} -> 1, _ -> 0\n42"),
        format!("case []: {head} -> 1, _ -> 0"),
    ] {
        let issue = compile(&source).err().unwrap();
        assert_eq!(issue.cause, Cause::AlternativeBindings);
        assert_eq!(&source[issue.range], head);
    }
}

#[test]
fn complementary_boolean_list_tests_cover_their_shared_lengths() {
    let source = r#"pub choose_head(xs:list bool) = case xs:
    [] -> 0
    [true,..] -> 1
    [false,..] -> 2
pub choose_tail(xs:list bool) = case xs:
    [] -> 0
    [..,true] -> 1
    [..,false] -> 2
pub mixed_widths(xs:list bool) = case xs:
    [] -> 0
    [true] -> 1
    [true,_,..] -> 3
    [false,..] -> 2
choose_head([])
choose_head([true,false])
choose_head([false,true])
choose_tail([true,false])
choose_tail([false,true])
mixed_widths([true])
mixed_widths([true,false])
mixed_widths([false,true])"#;
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [
            ("choose_head".into(), Some("list bool -> int".into())),
            ("choose_tail".into(), Some("list bool -> int".into())),
            ("mixed_widths".into(), Some("list bool -> int".into())),
        ]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        ["0", "1", "2", "2", "1", "1", "3", "2"]
    );
    assert_eq!(
        run("case [false]: [] -> 0, [true,..] | [false,..] -> 1").0,
        ["1"]
    );
}

#[test]
fn boolean_list_coverage_requires_both_tests_on_one_position_without_guards() {
    for source in [
        "case [true,false]: [] -> 0, [true,..] -> 1, [..,false] -> 2",
        "case [true]: [] -> 0, [true,..] if true -> 1, [false,..] -> 2",
        "case [true]: [] -> 0, [true,..] -> 1, [true,..] -> 2",
        "case [true,true]: [] -> 0, [true,true,..] -> 1, [false,true,..] -> 2",
        "case [true,true]: [] -> 0, [true,_,..] -> 1, [false,_,..] -> 2",
        "case [true,true]: [] -> 0, [true,false,..] -> 1, [false,false,..] -> 2, [_] -> 3",
    ] {
        assert_eq!(
            compile(source).err().unwrap().cause,
            Cause::NonExhaustiveCase,
            "{source}"
        );
    }
    for source in [
        "case [1]: [] -> 0, [true,..] -> 1, [false,..] -> 2",
        "case [true,1]: [] -> 0, [true,..] -> 1, [false,..] -> 2",
        "case [1]: [] -> 0, [_] -> 1, [true,_,..] -> 2, [false,_,..] -> 3",
        "pub bad(xs:list int) = case xs: [] -> 0, [_] -> 1, [true,_,..] -> 2, [false,_,..] -> 3\n7",
    ] {
        assert_eq!(
            compile(source).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{source}"
        );
    }
}

#[test]
fn unit_leaves_preserve_complementary_product_coverage() {
    let source = r#"pub choose(v:(unit,bool)) = case v:
    ((), true) -> 7
    ((), false) -> 8
choose(((), true))
choose(((), false))"#;
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(types, [("choose".into(), Some("((), bool) -> int".into()))]);
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["7", "8"]);
    assert_eq!(
        run("case {a:(), b:true}: {a: (), b: true} -> 7, {a: (), b: false} -> 8").0,
        ["7"]
    );

    for source in [
        "case ((), true): ((), true) -> 7",
        "case ((), true): ((), true) if true -> 7, ((), false) -> 8",
        "pub choose(v:{a?:unit,b:bool}) = case v: {a: (), b: true} -> 7, {a: (), b: false} -> 8\n0",
    ] {
        assert_eq!(
            compile(source).err().unwrap().cause,
            Cause::NonExhaustiveCase,
            "{source}"
        );
    }
    for source in [
        "case (1, true): ((), true) -> 7, ((), false) -> 8",
        "case (1, true): ((), true) -> 7, _ -> 8",
        "pub choose(v:(int,bool)) = case v: ((), true) -> 7, ((), false) -> 8\n0",
        "pub choose(v:{a?:unit,b:bool}) = case v: {a: ()=1, b: true} -> 7, {a: ()=(), b: false} -> 8\n0",
    ] {
        assert_eq!(
            compile(source).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{source}"
        );
    }
}

#[test]
fn ordinary_unit_case_constrains_the_scrutinee_type() {
    let source = r#"pub typed(x:unit) = case x: () -> 7
pub inferred x = case x: () -> 8
pub grouped(x:unit) = case x: (()) -> 9
pub fallback(x:unit) = case x: () if false -> 10, _ -> 11
typed(())
inferred(())
grouped(())
fallback(())"#;
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(types.len(), 4);
    for (name, displayed) in types {
        assert_eq!(displayed.as_deref(), Some("() -> int"), "{name}");
    }
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        ["7", "8", "9", "11"]
    );

    for source in [
        "pub bad(x:int) = case x: () -> 7\n0",
        "pub bad(x:int) = case x: _ -> 0, () -> 7\n0",
        "pub bad(x:unit) = case x: () if false -> 1, 2 -> 3, _ -> 4\n0",
    ] {
        assert_eq!(
            compile(source).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{source}"
        );
    }
    let guarded = "pub bad(x:unit) = case x: () if true -> 7\n0";
    assert_eq!(
        compile(guarded).err().unwrap().cause,
        Cause::NonExhaustiveCase
    );
}

#[test]
fn whole_list_aliases_cannot_rebind_an_item() {
    for source in [
        "pub f n = case n: [x,_] as x -> x, _ -> 0\n42",
        "case [1,2]: [x,..tail] as tail -> x, _ -> 0",
    ] {
        let issue = compile(source).err().unwrap();
        let duplicate = if source.contains("as x") { "x" } else { "tail" };
        assert_eq!(issue.cause, Cause::Duplicate(duplicate.into()));
        assert_eq!(source[issue.range].trim(), format!("as {duplicate}"));
    }
}

#[test]
fn record_defaults_do_not_hide_static_case_bindings() {
    let lib = Prelude::standard().unwrap();
    for (head, span, cause) in [
        ("{a=0,b} as a", "{a=0,b}", Cause::Duplicate("a".into())),
        ("{a: (x | y), b=0}", "x | y", Cause::AlternativeBindings),
    ] {
        for root in ["0", "f({a:7,b:8})"] {
            let source = format!("pub f r = case r: {head} -> 1, _ -> 9\n{root}");
            for issue in [
                compile(&source).err().expect("invalid case pattern"),
                lib.inspect_script(source.clone().into())
                    .err()
                    .expect("invalid case pattern"),
            ] {
                assert_eq!(issue.cause, cause, "{source}");
                assert_eq!(&source[issue.range], span, "{source}");
            }
        }
    }
}

#[test]
fn static_case_binder_check_does_not_evaluate_defaults() {
    let source = r#"pub f r = case r:
    {a: x, b: y = {say x; x+1}} -> y
    _ -> -1
f({a:2,})
f({a:4,b:9})
f({b:10,})"#;
    assert_eq!(
        run(source),
        (vec!["3".into(), "9".into(), "-1".into()], "2\n".into())
    );
}

#[test]
fn qualified_constructors_match_payload_choices_and_keep_their_bindings() {
    let regular =
        "pub f x = case x:\n    opt::just y -> y\n    opt::nil -> 9\n(f(opt::just 5), f(opt::nil))";
    assert_eq!(run(regular).0, ["(5, 9)"]);
    let nested = "pub f x = case x:
    opt::just ((y, 0) | (0, y)) -> y
    _ -> 9
(f(opt::just (0, 5)), f(opt::just (4, 0)), f(opt::just (3, 2)), f opt::nil)";
    assert_eq!(run(nested).0, ["(5, 4, 9, 9)"]);
    let bad = nested.replace("(0, y)", "(0, z)");
    let issue = compile(&bad).err().expect(&bad);
    assert_eq!(issue.cause, Cause::AlternativeBindings);
    assert_eq!(&bad[issue.range], "(y, 0) | (0, z)");
    let incomplete = nested.replace("_ -> 9", "opt::nil -> 9");
    let issue = compile(&incomplete).err().expect(&incomplete);
    assert_eq!(issue.cause, Cause::NonExhaustiveCase);
}

#[test]
fn a_constructor_commits_its_first_payload_choice_before_the_guard() {
    let src = "my f x = case x:
    opt::just ((y, _) | (_, y)) if {say y; y > 3} -> y
    _ -> 9
(f(opt::just (1, 5)), f(opt::just (4, 2)), f opt::nil)";
    let (roots, out) = run(src);
    assert_eq!(roots, ["(9, 4, 9)"]);
    assert_eq!(out, "1\n4\n");
}

#[test]
fn directly_bound_lambdas_check_cases_without_an_invocation() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "pub f = \\x -> case x:\n    y | z -> 1\n    _ -> 9\n0",
        "mod a:\n    pub f = \\x -> case x:\n        y | z -> 1\n        _ -> 9\n0",
    ] {
        let start = source.find("y | z").unwrap();
        for issue in [
            compile(source).err().unwrap(),
            lib.inspect_script(source.into()).err().unwrap(),
        ] {
            assert_eq!(issue.cause, Cause::AlternativeBindings);
            assert_eq!(issue.range, start..start + "y | z".len());
        }
    }
    let valid = r#"pub f = \x -> case x:
    (y, _) | (_, y) if {say y; y > 0} -> y
    _ -> 9
f((-1,2))
f((3,0))"#;
    assert_eq!(run(valid), (vec!["9".into(), "3".into()], "-1\n3\n".into()));
}

#[test]
fn incompatible_environments_fail_even_in_dead_arms() {
    for src in [
        "case 1: x | y -> 42",
        "case (1,2): _ -> 42, (x,0) | (_,_) -> 0",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::AlternativeBindings
        );
    }
    for src in [
        "case (1,2): (x,x) -> x",
        "case (1,2): (x,_) as x -> x",
        "case 1: x as x -> x",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::Duplicate("x".into())
        );
    }
}

#[test]
fn inner_cases_capture_the_lexical_subject() {
    assert_eq!(
        run("case 3:\n    x -> case 2:\n        y -> x + y").0,
        ["5"]
    );
    assert_eq!(
        run("case 10: ..9 -> 0, 10.. as y -> (case 1: a -> y + a)").0,
        ["11"]
    );
    assert_eq!(run("case 3: x -> (case 2: x -> x)").0, ["2"]);
}

#[test]
fn parser_captures_are_local_to_the_selected_path() {
    let src = r#"case "POST users": ~"GET :x" | ~"POST :x" -> x, _ -> "miss"
case "no": ~"GET :x" | ~"POST :x" -> x, _ -> "miss"
case ("GET names",4): (~"GET :x",n) -> (x,n), _ -> ("miss",0)"#;
    assert_eq!(run(src).0, [r#""users""#, r#""miss""#, r#"("names", 4)"#]);
}

#[test]
fn scalar_cases_return_whole_constructors_in_the_callers_frame() {
    let src = "my pick i=case {say i; i}:
    0 -> nil
    n if n>2 -> just (n+1)
    _ -> just 4
(pick 0,pick 1,pick 7)";
    let (roots, out) = run(src);
    assert_eq!(roots, ["(opt::nil, opt::just 4, opt::just 8)"]);
    assert_eq!(out, "0\n1\n7\n");
    let incomplete = "my pick i=case i:
    0 -> nil
    n if n>2 -> just (n+1)
pick 0";
    assert!(matches!(
        compile(incomplete).err().unwrap().cause,
        Cause::NonExhaustiveCase
    ));
    assert!(matches!(
        compile(
            "my pick i=case i: 0 -> nil, n -> just n
my a:opt str=pick 1
a"
        )
        .err()
        .unwrap()
        .cause,
        Cause::InconsistentTypes
    ));
}

#[test]
fn scalar_cases_keep_the_declared_arity_of_each_result() {
    for body in ["Pair::hit n (n+1)", "Pair::hit(n,n+1)"] {
        let src = format!(
            "enum Pair=hit int int|miss
pub f x=case x:
    1 -> Pair::miss
    n -> {body}
(f 1,f 2)"
        );
        let (_, types) = Prelude::standard()
            .unwrap()
            .inspect_script(src.clone().into())
            .unwrap();
        assert_eq!(types, [("f".to_owned(), Some("int -> Pair".to_owned()))]);
        assert_eq!(run(&src).0, ["(Pair::miss, Pair::hit 2 3)"]);
    }
    assert_eq!(
        run("my f (just:int)=case just: 0->just, n->just+n
f 8")
        .0,
        ["16"]
    );
}

#[test]
fn scalar_cases_construct_records_in_the_caller_after_checking_coverage() {
    let src = "struct P {x:int}
my pick i = case {say i; i}:
    0 -> P {x:1}
    n if n>0 -> P {x:n}
    _ -> P {x:2}
((pick 0).x, (pick 3).x, (pick (-1)).x)";
    let (roots, out) = run(src);
    assert_eq!(roots, ["(1, 3, 2)"]);
    assert_eq!(out, "0\n3\n-1\n");

    let incomplete = "struct P {x:int}\ncase 0: 0 -> P {x:1}";
    assert_eq!(
        compile(incomplete).err().unwrap().cause,
        Cause::NonExhaustiveCase
    );
    let missing = "struct P {x:int}\ncase 0: 0 -> missing {x:1}, _ -> P {x:2}";
    let err = compile(missing).err().unwrap();
    assert_eq!(err.cause, Cause::Unknown("missing".into()));
    assert_eq!(&missing[err.range], "missing");
}

#[test]
fn scalar_case_parameters_can_still_shadow_a_struct() {
    let src = "struct P {x:int}
my pick P i = case i: 0 -> P 2, _ -> P 4
pick (\\n -> 2*n) 1";
    assert_eq!(run(src).0, ["8"]);
}
