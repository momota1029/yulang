#![cfg(feature = "syntax")]
//! Check pattern names, projections, and scalar case annotations.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|d| panic!("{src}: {d:?}"));
    let mut out = Vec::new();
    let values = code.run(&mut out, 100).unwrap();
    (values, String::from_utf8(out).unwrap())
}

#[test]
fn file_patterns_keep_their_projections_when_linking_a_library() {
    let src = r#"use std::mark::typeset::*
my (d,k) = (10,4)
my read() = (d,k)
my (d, (k,_)) = {say "once"; (k,(d,true))}
my {x:a = d, y = a + k} = {}
(read(),d,k,a,y)"#;
    let (values, log) = run(src);
    assert_eq!(values, ["((10, 4), 4, 10, 4, 14)"]);
    assert_eq!(log, "once\n");
}

#[test]
fn linked_patterns_reject_duplicate_and_refutable_bindings() {
    for binding in [
        "my (a, (b,a))=(1,(2,3))",
        "pub (a,b)=(1,2)\n    our {x:a}={x:3,}",
    ] {
        let src = format!("mod child:\n    {binding}\n0");
        let err = compile(&src).err().unwrap();
        assert_eq!(err.cause, Cause::Duplicate("a".into()));
        assert_eq!(src[err.range].trim(), "a");
    }
    for binding in ["my (a,b)=(1,2,3)", "my [a]=[1]", "my (0,a)=(0,1)"] {
        assert!(compile(&format!("mod child:\n    {binding}\n0")).is_err());
    }
}

#[test]
fn destructuring_distinguishes_bindings_from_constructor_named_functions() {
    for (src, result) in [
        (
            "my some_opt = opt::just 1\nmy just x = some_opt\nsay: just 2",
            "just 1\n",
        ),
        ("my just(x) = x + 1\nsay: just(3)", "4\n"),
        ("my [..xs] = [1,2]\nsay xs", "[1, 2]\n"),
        ("my [..xs] = []\nsay xs", "[]\n"),
        ("my (x,y) = (1,2)\nsay (x,y)", "(1, 2)\n"),
        ("case opt::just 2: just x -> say x, nil -> say 0", "2\n"),
    ] {
        assert_eq!(run(src).1, result, "{src}");
    }
    let lib = Prelude::standard().unwrap();
    for (src, at) in [
        (
            "my some_opt = opt::just 1\nmy (just x) = some_opt",
            "just x",
        ),
        ("my ((opt::just x)) = opt::just 1", "opt::just x"),
        ("my (just(x)) = opt::just 1", "just(x)"),
        ("enum e = a int | b\nmy (e::a x) = e::a 1", "e::a x"),
        ("enum e = a int | b\nuse e::*\nmy (a x) = e::a 1", "a x"),
        ("my f z = {my (just x) = nil; z}\n3", "just x"),
        ("my [] = []", "[]"),
        ("my [first, ..rest] = [1]", "[first, ..rest]"),
        ("my f z = {my [..init, end] = [1]; z}\n3", "[..init, end]"),
    ] {
        for e in [
            lib.compile_script(src.into()).err().expect(src),
            lib.inspect_script(src.into()).err().expect(src),
        ] {
            assert_eq!(e.cause, Cause::RefutableParameter, "{src}: {e:?}");
            assert_eq!(&src[e.range], at, "{src}");
        }
    }
}

// §3.4, §3b.5. The form of the pattern decides, wherever a name could be
// bound. No use of the binding, and no written type, is needed.
#[test]
fn every_binding_place_rejects_each_pattern_that_can_miss() {
    let lib = Prelude::standard().unwrap();
    let forms = [
        ("true", "true"),
        ("(false)", "false"),
        ("1", "1"),
        ("1..3", "1..3"),
        ("\"a\"", "\"a\""),
        ("nil", "nil"),
        ("(just x)", "just x"),
        ("(true, x)", "true"),
        ("(x, (1, y))", "1"),
        ("{a: true}", "true"),
        ("true: bool", "true"),
        ("nil: opt int", "nil"),
        ("just x: opt int", "just x: opt int"),
        ("(just x): opt int", "just x"),
        ("(red: color, x)", "red"),
        ("(x: int, 1: int)", "1"),
        ("(red)", "red"),
        ("(color::blue)", "color::blue"),
    ];
    for (form, at) in forms {
        for place in [
            "our g(P) = 3",
            "our g x (P) = 3",
            "our g = \\(P) -> 3",
            "our g() =\n    my h(P) = 3\n    3",
            "mod m:\n    pub g(P) = 3",
            "our g(b) =\n    my (P) = b\n    3",
            "struct h {r: int} with:\n    our q.m(P) = 3",
            "act a:\n    our op: () -> int\n    our h(z, P) = 3",
        ] {
            let source = format!(
                "enum color = red | blue\nuse color::*\n{}\nsay 3",
                place.replace('P', form)
            );
            for issue in [
                lib.compile_script(source.as_str().into()).err(),
                lib.inspect_script(source.as_str().into()).err(),
            ] {
                let issue = issue.unwrap_or_else(|| panic!("accepted: {source}"));
                assert_eq!(
                    issue.cause,
                    Cause::RefutableParameter,
                    "{source}: {issue:?}"
                );
                assert_eq!(&source[issue.range], at, "{source}");
            }
        }
    }
    for source in [
        "my true = false\nsay 3",
        "my true: bool = true\nsay 3",
        "mod m:\n    my false = true\n    pub y = 1\nsay 3",
    ] {
        assert_eq!(
            compile(source).err().expect(source).cause,
            Cause::RefutableParameter,
            "{source}"
        );
    }
}

// The other side of the same rule: these cannot miss, or are not
// patterns of the bound value at all.
#[test]
fn total_forms_and_names_that_only_look_like_constructors_still_bind() {
    for (source, expected) in [
        ("our g((x, _), {a}) = x + a\nsay: g((1, 2), {a: 3,})", "4\n"),
        ("our g((true | false): bool) = 3\nsay: g true", "3\n"),
        ("our g(true: never) = 3\nsay 3", "3\n"),
        ("our g((1: int, x: never)) = 3\nsay 3", "3\n"),
        (
            "enum one = only int\nuse one::*\nour g(only x) = x\nsay 3",
            "3\n",
        ),
        ("enum one = only int\nour g(one::only x) = x\nsay 3", "3\n"),
        ("enum color = red | blue\nour g(red) = red\nsay: g 3", "3\n"),
        // A bare name at the head is the name that the binding defines.
        (
            "enum color = red | blue\nuse color::*\nmy red = 3\nsay red",
            "3\n",
        ),
        (
            "enum color = red | blue\nuse color::*\nour g() =\n    my red: int = 3\n    red\nsay: g()",
            "3\n",
        ),
        ("my nil = 3\nsay nil", "3\n"),
        (
            "enum color = red | blue\nuse color::*\nour red(x) = x\nsay: red 3",
            "3\n",
        ),
        ("our g x = case x: 1 -> 2, _ -> 3\nsay: g 5", "3\n"),
        (
            "enum choice = true | false\nour g(x) = case x: choice::true -> 3, _ -> 4\nsay: g choice::true",
            "3\n",
        ),
    ] {
        assert_eq!(run(source).1, expected, "{source}");
    }
}

#[test]
fn a_bare_unopened_name_binds_the_enum_and_warns_only_on_later_arms() {
    let source = r#"enum color = red | green | blue
my c = color::blue
case c:
    red -> "r"
    green -> "g"
    blue -> "b""#;
    let program = compile(source).unwrap();
    assert_eq!(program.run(&mut Vec::new(), 100).unwrap(), ["\"r\""]);
    let unreachable: Vec<_> = program
        .warnings()
        .iter()
        .map(|warning| {
            assert!(warning.message.contains("unreachable") && warning.message.contains("red"));
            &source[warning.range.clone()]
        })
        .collect();
    assert_eq!(unreachable, ["green", "blue"]);
    for (arms, expected) in [
        (
            "case color::blue: red -> case red: color::blue -> 1, _ -> 2",
            "1",
        ),
        (
            "case color::blue: red if false -> 1, color::blue -> 2, color::red -> 3",
            "2",
        ),
        ("case color::blue: color::red -> 1, color::blue -> 2", "2"),
        ("use color::*\ncase color::blue: red -> 1, blue -> 2", "2"),
        ("case opt::just 2: nil -> 1, just x -> x", "2"),
    ] {
        let src = format!("enum color = red | blue\n{arms}");
        let program = compile(&src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
        assert!(
            program.warnings().is_empty(),
            "{src}: {:?}",
            program.warnings()
        );
        assert_eq!(
            program.run(&mut Vec::new(), 100).unwrap(),
            [expected],
            "{src}"
        );
    }
    let e = compile("enum color = red | blue\nred").err().unwrap();
    assert_eq!(e.cause, Cause::Unknown("red".into()));
}

#[test]
fn tagged_scalar_payloads_test_and_cover_the_value_behind_a_name() {
    let src = "my f x = case x: :flag true -> 1, :flag false -> 0\n\
               my yes = :flag true\nmy no = :flag false\n(f yes, f no)";
    assert_eq!(run(src).0, ["(1, 0)"]);
    assert_eq!(
        run("my x = :flag false\ncase x: :flag true -> 1, _ -> 2").0,
        ["2"]
    );
    assert_eq!(
        run("my x = :num 4\ncase x: :num 0..2 -> 1, :num v -> v + 2").0,
        ["6"]
    );
    for arms in [
        ":flag true -> 1",
        ":flag true if true -> 1, :flag false -> 0",
        ":flag false -> 0, :flag false -> 1",
    ] {
        let src = format!("my x = :flag true\ncase x: {arms}");
        let e = compile(&src).err().expect(&src);
        assert_eq!(e.cause, Cause::NonExhaustiveCase, "{src}: {e:?}");
    }
}

#[test]
fn public_names_survive_private_shadowing_for_duplicate_detection() {
    for source in [
        "pub a=1\npub a=2\na",
        "our a=1\nour a=2\na",
        "pub a=1\nmy a=3\nour a=2\na",
        "our f a b = a+b\npub f a = a\n0",
        "pub (a, b) = (0,1)\npub a = 2\na",
    ] {
        let err = compile(source).err().unwrap();
        let name = source[err.range].trim();
        assert!(matches!(name, "a" | "f"));
        assert_eq!(err.cause, Cause::Duplicate(name.into()));
    }
    assert_eq!(run("my a=1\nmy a=a+1\na").0, ["2"]);
    assert_eq!(run("pub a=1\nmy a=a+1\na").0, ["2"]);
    assert_eq!(run("pub f a = a\nour g a = a\nf (g 42)").0, ["42"]);
}

#[test]
fn subjectless_case_is_a_single_argument_function() {
    for (source, roots) in [
        (
            "my choose = case: 0 -> 1, _ -> 2\n(choose 0, choose 9)",
            "(1, 2)",
        ),
        (
            "my apply f x = f x\napply (case: (a,b) -> a+b) (10,20)",
            "30",
        ),
        ("5 | (case: 5 -> 1, _ -> 2)", "1"),
        ("5 | case:\n    5 -> 1\n    _ -> 2", "1"),
        (
            "my x = 41\nmy choose = case: x -> x + 1\n(choose 5, x)",
            "(6, 41)",
        ),
        (
            "my choose = case: _ -> (case: 7 -> 9, _ -> 0)\nchoose 0 7",
            "9",
        ),
    ] {
        assert_eq!(
            run(source),
            (vec![roots.to_owned()], String::new()),
            "{source}"
        );
    }
}

#[test]
fn subjectless_case_keeps_the_guard_order_and_latent_effects() {
    let source = "our choose = case: _ -> 1, n if ({say n; true}) -> 2\nchoose 5";
    let explicit = source.replace("case:", "\\x -> case x:");
    let lib = Prelude::standard().unwrap();
    let (actual, inferred) = lib.inspect_script(source.into()).unwrap();
    let (_, expected) = lib.inspect_script(explicit.into()).unwrap();
    assert_eq!(inferred, expected);
    assert!(format!("{inferred:?}").contains("[out]"), "{inferred:?}");
    let mut output = Vec::new();
    assert_eq!(actual.run(&mut output, 100).unwrap(), ["1"]);
    assert!(output.is_empty());

    let reached = "my choose = case: x if ({say x; x < 0}) -> 1, _ -> 2\n(choose 5, choose (-1))";
    assert_eq!(run(reached), (vec!["(2, 1)".into()], "5\n-1\n".into()));
}

#[test]
fn subjectless_case_reports_the_original_pattern_range() {
    let source = "// 日本語\nmy choose = case: 0 -> 1\nchoose 0";
    let error = compile(source).err().unwrap();
    assert_eq!(error.cause, Cause::NonExhaustiveCase);
    assert_eq!(&source[error.range], "0");
}

#[test]
fn products_bind_in_module_block_and_parameter_positions() {
    for src in [
        "my (a,b)=(1,2)\na+b",
        "my y = {my (a,b) = (1,2); a+b}\ny",
        "my f (x,y) = x+y\nf (1,2)",
        "my f ((_,x),y) = x+y\nf ((7,1),2)",
    ] {
        assert_eq!(run(src).0, ["3"]);
    }
    assert_eq!(run("my {x,y} = {x:2,y:3}\nx+y").0, ["5"]);
    assert_eq!(
        run("my {x:a,y:(b,c), ..r} = {x:2,y:(3,4)}\na+b+c+r.x").0,
        ["11"]
    );
    assert_eq!(run("my {x:a = 4, y = a + 2} = {}\na+y").0, ["10"]);
    assert_eq!(run("my (x,y): (int, int) = (1,2)\nx+y").0, ["3"]);
}

#[test]
fn evaluate_rhs_once_before_shadowing_and_skip_present_defaults() {
    let (roots, out) = run("my a = 10
my (a, (b,_)) = ({say 1;1},({say 2;a},0))
my {x = ({say 3;20}), y = x+b} : {x?:int} = {x:2,}
(a,b,x,y)");
    assert_eq!(roots, ["(1, 10, 2, 12)"]);
    assert_eq!(out, "1\n2\n");
}

#[test]
fn case_defaults_check_the_solved_input_of_each_projection() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "our f (p:{a:{w:int}})=case p.a: {w=4} -> w",
        "our f (xs:list {w:int})=case xs[0]: {w=4} -> w",
        "our f (xs:list {w:int})=case xs: [] -> 0, [{w=4},..] -> w",
        "our f (p:list {a:array {w:int}})=case p[0].a: [..,{w=4}] if true -> w, _ -> 0",
        "our f (p:(int,{w:int}))=case p.1: {w=4} -> w",
    ] {
        let err = lib
            .inspect_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(&src[err.range], "w=4", "{src}");
        for allowed in ["{w?:int}", "{n:int}"] {
            let src = src.replace("{w:int}", allowed);
            lib.inspect_script(src.clone().into())
                .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        }
    }
}

#[test]
fn declaration_defaults_reject_statically_required_fields() {
    for src in [
        "my {x=2} = {x:1,}\nx",
        "pub {x=2} = {x:1,}\nx",
        "pub read(p: {x:int}) = {my q = p; my {x=2} = q; x}",
        r"pub wrapper() = {my local = \() -> {my {x=2} = {x:1,}; x}; 0}",
        "my {p:{x=2}} : {p:{x:int}} = {p:{x:9,},}\nx",
        "my make n = {p:{x:n,},}\nmy {p:{x=2}} = make 9\nx",
        "my {x=2} = {..{x:9,}}\nx",
        "pub choose(b:bool) =
    my r = if b: ({x:3,}) else: ({x:4,})
    my {x=2} = r
    x",
        "pub choose(b:bool) =
    my r = if b: ({p:{x:3,},}) else: ({})
    my {p:{x=2} = {x:9,}} = r
    x",
    ] {
        let lib = Prelude::standard().unwrap();
        let err = lib
            .inspect_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(src[err.range].trim(), "x=2", "{src}");
    }
}

#[test]
fn declaration_defaults_keep_optional_views_and_missing_paths() {
    let src = "pub from_annotation(p: {x?:int}) = {my {x=2} = p; x}
my from_inference p = {my {x=3} = p; x}
my from_formal {x=4} = x
my {p:{x=5}} : {p:{x?:int}} = {p:{x:9,},}
pub choose(b:bool) =
    my r = if b: ({p:{x:7,},}) else: ({})
    my {p:{x=6} = {}} = r
    x
((from_annotation {}, from_annotation {x:1,}),
 (from_inference {}, from_inference {x:1,}),
 (from_formal {}, from_formal {x:1,}), x, (choose true, choose false))";
    assert_eq!(run(src).0, ["((2, 1), (3, 1), (4, 1), 9, (7, 6))"]);
}

#[test]
fn declaration_defaults_respect_the_lexical_scope_of_inline_lambda_inputs() {
    let src = r"pub supplied() = (\p -> {my {x=2} = p; x}) {x:1,y:7}
pub omitted() = (\p -> {my {x=2} = p; x}) {}
pub optional() = (\(p:{x?:int}) -> {my {x=2} = p; x}) {x:1,}
pub nested() = (\p -> (\() -> {my {x=2} = p; x})()) {x:1,}
pub result() = ((\p -> {my {x=2} = p; p}) {x:1,}).x
(supplied(), omitted(), optional(), nested(), result())";
    assert_eq!(run(src).0, ["(1, 2, 1, 1, 1)"]);

    for src in [
        r"pub bad() = (\(p:{x:int}) -> {my {x=2} = p; x}) {x:1,}",
        r"pub bad() = (\p -> {my {x:first} = p; my {x=2} = p; first+x}) {x:1,}",
        r"pub bad() = (\p -> {my q = p; my {x:first} = q; my {x=2} = p; first+x}) {x:1,}",
        r"pub bad() = (\p -> {my first = p.x; my {x=2} = p; first+x}) {x:1,}",
        r"my actual = (\p -> p) {x:1,}
my {x=2} = actual
x",
    ] {
        let err = compile(src).err().unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(src[err.range].trim(), "x=2", "{src}");
    }
}

#[test]
fn local_ascriptions_and_closed_call_domains_require_fields() {
    for src in [
        r"pub bad() = (\p -> {my q:{x:int}=p; my {x=2}=p; x}) {x:1,}",
        r"pub bad() = (\p -> {my q:{sub:{x:int}}=p; my {sub:{x=2}}=p; x}) {sub:{x:1,},}",
        r"my take (r:{x:int}) = r.x
pub bad() = (\p -> {my seen=take p; my {x=2}=p; seen+x}) {x:1,}",
        r"my take {hint=0} (n:int) (r:{x:int}) = n+r.x
pub bad() = (\p -> {my seen=take(1,p); my {x=2}=p; seen+x}) {x:1,}",
        r"my take {hint=0} (n:int) (r:{x:int}) = n+r.x
pub bad() = (\n p -> {my seen=take(n,p); my {x=2}=p; seen+x})(1,{x:1,})",
        r"my take {hint=0} (n:int) (r:{x:int}) = n+r.x
pub bad() = (\p -> {my seen=take(1,p,hint=7); my {x=2}=p; seen+x}) {x:1,}",
    ] {
        let err = compile(src).err().unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(src[err.range].trim(), "x=2", "{src}");
    }

    let src = r"my take (r:{x?:int}) = {my {x=3}=r; x}
pub present() = (\p -> {my q:{x?:int}=p; my n=take p; my {x=2}=p; (n,x)}) {x:1,}
pub absent() = (\p -> {my n=take p; my {x=2}=p; (n,x)}) {}
(present(), absent())";
    assert_eq!(run(src).0, ["((1, 1), (3, 2))"]);
}

#[test]
fn enclosing_lambdas_do_not_change_an_inner_formals_presence_contract() {
    let src = r"my consume(q:{x:int}) = q.x
pub projected() = (\() -> ((\p -> {my {x=2}=p;p}) {x:1,}).x)()
pub ascribed() = (\() -> {my q:{x:int}=(\p -> {my {x=2}=p;p}) {x:1,}; q.x})()
pub passed() = (\() -> consume ((\p -> {my {x=2}=p;p}) {x:1,}))()
(projected(), ascribed(), passed())";
    assert_eq!(run(src).0, ["(1, 1, 1)"]);

    let src = r"pub bad() = (\p -> (\() -> {my {x:first}=p; my {x=2}=p; first+x})()) {x:1,}";
    let err = compile(src).err().unwrap_or_else(|| panic!("{src}"));
    assert_eq!(err.cause, Cause::InconsistentTypes);
    assert_eq!(src[err.range].trim(), "x=2");
}

#[test]
fn inline_and_callback_calls_use_only_their_known_product_domains() {
    for src in [
        r"pub bad() = (\p -> {(\(q:{x:int})->0) p; my {x=2}=p; x}) {x:1,}",
        r"my invoke(k,p)=k p
my need(q:{x:int})=q.x
pub bad() = (\p -> {my seen=invoke(need,p); my {x=2}=p; seen+x}) {x:1,}",
        r"my need(m:int,q:{x:int}) = if m == 0: q.x else: recur(m-1,q)
my recur(m:int,p) = (\q -> {my seen=need(m,q);my {x=2}=q; seen+x}) p
recur(1,{x:1,})",
    ] {
        let err = compile(src).err().unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(src[err.range].trim(), "x=2", "{src}");
    }

    let src = r"my ignore(k,p)=0
my unrelated(k,p)={k {x:8,}; p}
my need(q:{x:int})=q.x
pub from_absence() = (\p -> {ignore(need,p); my {x=2}=p; x}) {}
pub from_unrelated() = (\p -> {unrelated(need,p); my {x=2}=p; x}) {y:7,}
pub from_presence() = (\p -> {ignore(need,p); my {x=2}=p; x}) {x:1,}
(from_absence(), from_unrelated(), from_presence())";
    assert_eq!(run(src).0, ["(2, 2, 1)"]);

    let src = r"my invoke(k,p)=k p
my need(q:{x:int})=q.x
pub f() = (\() -> invoke(need, ((\p -> {my {x=2}=p;p}) {x:1,})))()
f()";
    assert_eq!(run(src).0, ["1"]);
}

#[test]
fn declaration_defaults_follow_the_written_record_result_view() {
    let src = r#"my widen (p:{x:int}): {x?:int} = p
my choose (b:bool): {x?:int} = if b: ({x:1,}) else: ({x:3,})
my {x:a={say "absent";2}} = widen {x:1,}
my {x:b=2} = choose true
my {x:c=2} = choose false
(a,b,c)"#;
    assert_eq!(run(src), (vec!["(1, 1, 3)".into()], String::new()));
    let src = r"pub view(b:bool): {child:{x?:int}} = if b: ({child:{x:1,},}) else: ({child:{x:3,},})
my {child:{x:a=2}} = view true
my child = (view false).child
my {x:b=2} = child
my {x:c=2} = (view(false)).child
my tuple(b:bool): ({x?:int},int) = ((if b: ({x:1,}) else: ({x:3,})),0)
my ({x:d=2},_) = tuple true
my {x:e=2} = (tuple(false)).0
my nested(b:bool): {payload:({x?:int},int)} = {payload:((if b: ({x:1,}) else: ({x:3,})),0),}
my {payload:({x:f=2},_)} = nested true
(a,b,c,d,e,f)";
    assert_eq!(run(src), (vec!["(1, 3, 3, 1, 3, 1)".into()], String::new()));
    let src = r"my widen (p:{x:int}): {x?:int} = p
my actual = {x:1,}
my {x:first=2} = widen actual
my {x:second=2} = actual
(first,second)";
    let err = compile(src).err().unwrap_or_else(|| panic!("{src}"));
    assert_eq!(err.cause, Cause::InconsistentTypes);
    assert_eq!(src[err.range].trim(), "x:second=2");

    for src in [
        r"my keep (p:{x:int}): {x:int} = p
my {x=2} = keep {x:1,}
x",
        r"my choose (b:bool): {x:int} = if b: ({x:1,}) else: ({x:3,})
my {x=2} = choose true
x",
        r"my view(b:bool): {child:{x:int}} = if b: ({child:{x:1,},}) else: ({child:{x:3,},})
my {x=2} = (view(false)).child
x",
        r"my tuple(b:bool): ({x:int},int) = ((if b: ({x:1,}) else: ({x:3,})),0)
my ({x=2},_) = tuple true
x",
        r"my tuple(b:bool): ({x:int},int) = ((if b: ({x:1,}) else: ({x:3,})),0)
my {x=2} = (tuple(false)).0
x",
        r"my nested(b:bool): {payload:({x:int},int)} = {payload:((if b: ({x:1,}) else: ({x:3,})),0),}
my {payload:({x=2},_)} = nested true
x",
    ] {
        let err = compile(src).err().unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(src[err.range].trim(), "x=2", "{src}");
    }
}

#[test]
fn public_types_keep_the_written_record_result_view() {
    let declarations = r#"pub view(b:bool): {child:{x?:int,y:int},marker:int} =
    if b: ({child:{x:1,y:8,hidden:20},marker:10,other:90}) else: ({child:{x:3,y:9,hidden:30},marker:11,other:91})
pub value = view true
pub alias = value
pub child = alias.child
pub forwarded() = {say "called"; alias}
pub own = {child:{x:7,y:8},marker:0}
pub carry (b:bool): ({x?:int,y:int},int) =
    ((if b: ({x:1,y:8,hidden:20}) else: ({x:3,y:9,hidden:30})),10)
pub tuple_value = carry false
pub tuple_child = tuple_value.0"#;
    let source = [
        declarations,
        r#"
my {child:{x:a={say "unwanted";2},y}} = forwarded()
my {x:b={say "unwanted";2}} = tuple_child
(a,y,b)"#,
    ]
    .concat();
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.clone().into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("view", "bool -> {child: {x?: int, y: int}, marker: int}"),
            ("value", "{child: {x?: int, y: int}, marker: int}"),
            ("alias", "{child: {x?: int, y: int}, marker: int}"),
            ("child", "{x?: int, y: int}"),
            (
                "forwarded",
                "() -> [out] {child: {x?: int, y: int}, marker: int}"
            ),
            ("own", "{child: {x: int, y: int}, marker: int}"),
            ("carry", "bool -> ({x?: int, y: int}, int)"),
            ("tuple_value", "({x?: int, y: int}, int)"),
            ("tuple_child", "{x?: int, y: int}"),
        ]
        .map(|(name, ty)| (name.into(), Some(ty.into()))),
    );
    assert_eq!(run(&source), (vec!["(1, 8, 3)".into()], "called\n".into()));
    for (usage, cause, site) in [
        ("child.hidden", Cause::Unknown("hidden".into()), ".hidden"),
        ("value.other", Cause::Unknown("other".into()), ".other"),
        (
            "tuple_child.hidden",
            Cause::Unknown("hidden".into()),
            ".hidden",
        ),
        ("child.x", Cause::InconsistentTypes, ".x"),
        ("my {y=2}=child", Cause::InconsistentTypes, "y=2"),
        ("my {x=2}=own.child", Cause::InconsistentTypes, "x=2"),
    ] {
        let source = format!("{declarations}\n{usage}");
        let error = compile(&source).err().unwrap_or_else(|| panic!("{usage}"));
        assert_eq!(error.cause, cause, "{usage}");
        assert_eq!(source[error.range].trim(), site, "{usage}");
    }
}

#[test]
fn duplicate_binders_and_wrong_shapes_are_errors() {
    for src in [
        "my (a,(_,a)) = (1,(2,3))\na",
        "my {x:a,y:a} = {x:1,y:2}\na",
        "my bad (a,a) = 0\n42",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::Duplicate("a".into())
        );
    }
    for src in [
        "my (x,y) = (1,2,3)",
        "my (x,y) = 1",
        "my {x,y} = {x:1,}",
        "my (true,y) = (true,2)",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn separate_scalar_stages_bind_the_latest_name_without_losing_the_first_input() {
    let lib = Prelude::standard().unwrap();
    let source = r#"pub f (x:int) (x:bool) = x
pub partial = f 7
pub plain x x = x
pub compact(x:int)(x:bool) = x
pub explicit = \x -> \y -> y
f ({say "first"; 1}) ({say "second"; true})
partial false
plain false 9
compact(2)(true)"#;
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [
            ("f".into(), Some("int -> bool -> bool".into())),
            ("partial".into(), Some("bool -> bool".into())),
            ("plain".into(), Some("any -> 'a -> 'a".into())),
            ("compact".into(), Some("int -> bool -> bool".into())),
            ("explicit".into(), Some("any -> 'a -> 'a".into())),
        ]
    );
    let mut stdout = Vec::new();
    assert_eq!(
        script.run(&mut stdout, 100).unwrap(),
        ["true", "false", "9", "true"]
    );
    assert_eq!(stdout, b"first\nsecond\n");

    let invalid_first = "pub f (x:int) (x:bool) = x\nf false true";
    assert_eq!(
        compile(invalid_first).err().unwrap().cause,
        Cause::InconsistentTypes
    );
    let duplicate = "pub f ((x,x)) = x\nf (1,true)";
    let issue = compile(duplicate).err().unwrap();
    assert_eq!(issue.cause, Cause::Duplicate("x".into()));
    let second = duplicate.match_indices('x').nth(1).unwrap().0;
    assert_eq!(issue.range, second..second + 1);
}

#[test]
fn a_written_result_is_checked_after_separate_scalar_shadowing() {
    let lib = Prelude::standard().unwrap();
    let source = r#"our keep (x:bool): bool = x
pub pick (x:int) (x:bool): bool = if x: keep x else: false
pub alpha (x:int) (y:bool): bool = if y: keep y else: false
pub compact(x:int)(x:bool): bool = x
pick ({say "first"; 1}) ({say "second"; true})
alpha 2 false
compact(3)(true)"#;
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    for name in ["pick", "alpha", "compact"] {
        assert!(
            types.contains(&(name.into(), Some("int -> bool -> bool".into()))),
            "{types:?}"
        );
    }
    let mut out = Vec::new();
    assert_eq!(
        script.run(&mut out, 100).unwrap(),
        ["true", "false", "true"]
    );
    assert_eq!(out, b"first\nsecond\n");

    for (source, body) in [
        ("pub f (x:int) (x:bool): int = x\nf 1 true", "x"),
        ("pub f (x:int) (y:bool): int = y\nf 1 true", "y"),
        ("pub f (x:int) (x:bool): int = x\n0", "x"),
    ] {
        let issue = compile(source).err().unwrap();
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{issue:?}");
        assert_eq!(source[issue.range].trim(), body);
    }
    for source in [
        "pub f(x:int, x:bool): bool = x\nf(1,true)",
        "pub f ((x,x)): bool = x\nf (1,true)",
        "{my f (x:int) (x:bool): bool = x; f 1 true}",
        "pub f (x:int) (x:bool): bool = if x: true else: f 0 true\nf 1 false",
        "pub f (x:int) (x:bool): bool = g 0\npub g (z:int): bool = f z true\nf 1 false",
    ] {
        let issue = compile(source).err().unwrap();
        assert_eq!(
            issue.cause,
            Cause::Duplicate("x".into()),
            "{source}: {issue:?}"
        );
        assert_eq!(source[issue.range].trim(), "x");
    }
}

#[test]
fn one_written_argument_group_rejects_duplicate_binders_without_a_result_annotation() {
    for source in [
        "our f(x,x)=x\nf(1,true)",
        "pub f(x:int,x:bool)=x\n0",
        "{my f(x:int,x:bool)=x; f(1,true)}",
        "our f((a as x),x)=x\n0",
        "our f({a:x},(x,_))=x\n0",
    ] {
        let issue = compile(source).err().unwrap();
        assert_eq!(issue.cause, Cause::Duplicate("x".into()), "{source}");
        let second = source.match_indices('x').nth(1).unwrap().0;
        assert_eq!(issue.range, second..second + 1, "{source}");
    }
    let controls = r#"pub shadow(x:int)(x:bool) = x
pub distinct(x:int,y:bool) = y
our discard(_,_) = 7
(shadow(1,true), distinct(1,false), discard(1,true))"#;
    assert_eq!(run(controls).0, ["(true, false, 7)"]);

    for params in ["(x:int,{a = {say x; x}})", "(x:int) ({a = {say x; x}})"] {
        let source = format!("our f{params} = a\nf(5,{{}})\nf(8,{{a:9,}})");
        let lib = Prelude::standard().unwrap();
        let (script, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(
            types,
            [(
                "f".into(),
                Some("int -> {a?: 'a} -> [out] ('a | int)".into())
            )]
        );
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 100).unwrap(), ["5", "9"]);
        assert_eq!(out, b"5\n");
    }
}

#[test]
fn lambda_scalar_stages_shadow_like_nested_lambdas() {
    let source = r#"pub f = \x x -> x
pub typed = \(x:int) (x:bool) -> x
pub explicit = \x -> \x -> x
f ({say "first"; 1}) ({say "second"; true})
typed 2 false
explicit false 9"#;
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [
            ("f".into(), Some("any -> 'a -> 'a".into())),
            ("typed".into(), Some("int -> bool -> bool".into())),
            ("explicit".into(), Some("any -> 'a -> 'a".into())),
        ]
    );
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 32).unwrap(), ["true", "false", "9"]);
    assert_eq!(out, b"first\nsecond\n");
    for duplicate in [
        r#"my f = \(x,x) -> x
f (1,true)"#,
        r#"pub f = \&r x x -> x
0"#,
    ] {
        assert_eq!(
            compile(duplicate).err().unwrap().cause,
            Cause::Duplicate("x".into())
        );
    }
}

#[test]
fn local_product_binders_must_be_distinct_before_specialization() {
    for source in [
        "our go p = {my (x,x) = p; x}\n0",
        "our go p = {my ((x,y),x) = p; 7}\n0",
        "our go = \\p -> {my {a:x,b:x} = p; x}\n0",
        "our go p = {my (x,x) = p; x}\ngo((1,2))",
    ] {
        let err = compile(source).err().expect("duplicate binder accepted");
        let second = source.match_indices('x').nth(1).unwrap().0;
        assert_eq!(err.cause, Cause::Duplicate("x".into()), "{source}");
        assert_eq!(err.range, second..second + 1, "{source}");
    }
    let shadow = "our go p = {my (_,_) = p; my (x,_) = p; my (_,x) = p; x}\ngo((1,2))";
    assert_eq!(run(shadow).0, ["2"]);
}

#[test]
fn alias_binders_are_checked_without_specializing_the_pattern() {
    let lib = Prelude::standard().unwrap();
    for (source, duplicate) in [
        (
            r#"our f (x as x) = x
0"#,
            "x",
        ),
        (
            r#"our f ((x,_) as x) = x
0"#,
            "x",
        ),
        (
            r#"our f (x as x) = x
f(6)"#,
            "x",
        ),
        (
            r#"pub f = \(x as x) -> x
0"#,
            "x",
        ),
        (
            r#"our go p = {my (x,(_ as x)) = p; x}
0"#,
            "x",
        ),
        (
            r#"mod inner:
    pub f ((x,_) as x) = x
0"#,
            "x",
        ),
    ] {
        for issue in [
            compile(source).err().expect("duplicate alias accepted"),
            lib.inspect_script(source.into())
                .err()
                .expect("duplicate alias accepted by inspection"),
        ] {
            assert_eq!(issue.cause, Cause::Duplicate(duplicate.into()), "{source}");
            assert_eq!(source[issue.range].trim(), "as x", "{source}");
        }
    }

    // A new arm may bind a name that is already in the outer scope.
    let source = "my x = 9\ncase (3,4): (a,_) as x -> (a,x)";
    assert_eq!(run(source).0, ["(3, (3, 4))"]);
}

#[test]
fn irrefutable_aliases_share_the_whole_input_and_the_binding_scope() {
    let (values, stdout) = run(r#"pub x as y = {say 1; 3}
pub ((first, _) as pair) = (x, y + 1)
(first, pair, x, y)
{my {a:(p as q), b = {say q; q + 1}} as whole = {a:2,}; (p,q,b,whole)}
(\(n as saved) -> n+saved) 3"#);
    assert_eq!(values, ["(3, (3, 4), 3, 3)", "(2, 2, 3, {a: 2})", "6"]);
    assert_eq!(stdout, "1\n2\n");

    let (typed, _) = run(r#"my ((x:float) as y) = 3
(x, y)
pub pair (((x,_): (int,int)) as whole) = (x,whole)
pair (3,4)"#);
    assert_eq!(typed, ["(3.0, 3)", "(3, (3, 4))"]);
    for source in [
        "my ((x:int) as y) = true\n(x,y)",
        "pub pair (((x,_): (int,int)) as whole) = (x,whole)\npair (true,4)",
    ] {
        assert_eq!(
            compile(source).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn aliases_preserve_scalar_calls_and_width_polymorphism() {
    let source = r#"our twice((n as saved):int) = n + saved
our project({a:(first as same)} as whole) = (first + same, whole)
twice(2)
twice(5)
project({a:4,})
project({a:6,b:true})"#;
    assert_eq!(
        run(source).0,
        ["4", "10", "(8, {a: 4})", "(12, {a: 6, b: true})"]
    );
}

#[test]
fn aliases_of_formals_keep_the_existing_callback_permission() {
    let setup = r#"act ask:
    our get: () -> int
our run(n:int, action:[ask] _) = catch action:
    ask::get(), k -> k n
    v -> v
"#;
    let exposed = format!(
        r#"{setup}our invoke(((f: () -> [ask] _) as g)) = run(2, g())
our z() = ask::get()
invoke(z)"#
    );
    assert_eq!(run(&exposed).0, ["2"]);
    let protected = format!(
        r#"{setup}our invoke(f as g) = run(2, g())
our z() = ask::get()
run(9, invoke(z))"#
    );
    assert_eq!(run(&protected).0, ["9"]);
}

#[test]
fn both_names_of_an_alias_are_available_after_initialization() {
    let early = r#"our obtain() = saved
pub early = obtain()
pub value as saved = 7
(early, value, saved)"#;
    assert_eq!(run(early).0, ["(7, 7, 7)"]);
    let stored = r#"our maker(n:int) = \() -> n
pub original as copy = maker(4)
(original(), copy())"#;
    for spelling in [
        stored.to_owned(),
        stored.replace("original as copy", "(original as copy)"),
    ] {
        let (script, types) = Prelude::standard()
            .unwrap()
            .inspect_script(spelling.into())
            .unwrap();
        assert_eq!(
            types,
            [
                ("maker".into(), Some("int -> () -> int".into())),
                ("copy".into(), Some("() -> int".into())),
                ("original".into(), Some("() -> int".into())),
            ]
        );
        assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["(4, 4)"]);
    }
    let linked = r#"mod child:
    pub x as y = 3
(child::x, child::y)"#;
    assert_eq!(run(linked).0, ["(3, 3)"]);
    let wildcard = r#"mod child:
    pub _ as _ = 2
    pub _ as kept = 3
child::kept"#;
    assert_eq!(run(wildcard).0, ["3"]);
    assert!(compile(&format!("{wildcard}\nchild::_")).is_err());
    let unequal_views = r#"mod child:
    pub ((x:float) as y) = 3
(child::x, child::y)"#;
    assert!(matches!(
        compile(unequal_views).err().unwrap().cause,
        Cause::Unsupported(_)
    ));
}

#[test]
fn scalar_annotation_is_a_constraint_not_an_arm_test() {
    assert_eq!(run("case 41:\n    n: int -> n\n    _ -> 0").0, ["41"]);
    assert_eq!(
        run("case 41:\n    n: int if n < 0 -> 87\n    _ -> 42").0,
        ["42"]
    );
    let dead = "case 41:\n    _ -> 0\n    n: str -> 1";
    assert_eq!(compile(dead).err().unwrap().cause, Cause::InconsistentTypes);
    for source in [
        "case 41:\n    n: str -> 0\n    _ -> 1",
        "case 41:\n    n: str if false -> 0\n    _ -> 1",
        "case true:\n    n: int -> 0\n    _ -> 1",
        "pub f (subject: bool) = case subject:\n    n: int -> 0\n    _ -> 1",
    ] {
        let err = compile(source)
            .err()
            .expect("inconsistent annotation accepted");
        assert!(!matches!(err.cause, Cause::Unsupported(_)), "{err:?}");
    }
}

#[test]
fn subject_runs_once_and_only_the_typed_binding_is_widened() {
    let (roots, out) =
        run("case {say 1; 41}:\n    n: float if {say 2; n > 80.0} -> 87\n    n -> n+1");
    assert_eq!(roots, ["42"]);
    assert_eq!(out, "1\n2\n");
    assert_eq!(
        run("case 41:\n    n: float -> n / 2.0\n    _ -> 0.0").0,
        ["20.5"]
    );
}

#[test]
fn exported_types_keep_the_subject_demand_and_the_binder_result() {
    let source = "pub choose n = case n:
    value: int -> value
    _ -> 0";
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(types, [("choose".into(), Some("int -> int".into()))]);
    assert_eq!(
        run(&format!(
            "{source}
choose 41"
        ))
        .0,
        ["41"]
    );
}

#[test]
fn grouping_inside_scalar_case_annotations_preserves_the_required_view() {
    let source = include_str!("fixtures/grouped-scalar-case-annotation.yu");
    assert_eq!(
        run(source).1,
        "41.0\n1\n41.0\n42\n(41.0, (41, true))\n(41.0, 41, true)\n41.0\n(41.0, true, 2)\n(41.0, true)\n"
    );
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(types, [("pick".into(), Some("int -> float".into()))]);

    // The grouped scalar is looked up at its written occurrence,
    // independently of a same-name alias in the enclosing module.
    let scoped = "type scalar=int
mod m:
    type scalar=float
    pub pick(n:int)=case n: x:((scalar))->x
say: m::pick 41";
    assert_eq!(run(scoped).1, "41.0\n");

    // The existing nominal unary-payload route also uses the scalar decoder.
    let nominal = "pub f () = case opt::just 41:
    opt::just (n: ((float))) -> n / 2.0
    _ -> 0.0
f()";
    assert_eq!(run(nominal).0, ["20.5"]);
}

#[test]
fn grouped_scalar_case_annotations_keep_dormant_constraints() {
    for source in [
        "our f(n:int)=case n: x:((bool))->0, _->1\nsay 3",
        "our f(n:int)=case n: _->1, x:((bool))->0\nsay 3",
        "our f(n:int)=case (:pt n): :pt raw->raw, :pt (x:((bool)))->0\nsay 3",
    ] {
        let issue = compile(source).err().expect(source);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}: {issue:?}");
    }
    // A guard does not supply coverage, even with a grouped annotation.
    let guard = "our f(n:int)=case n: x:((int)) if true->x\nsay: f 41";
    assert_eq!(
        compile(guard).err().expect(guard).cause,
        Cause::NonExhaustiveCase
    );

    // The brackets of a singleton product are not scalar grouping.
    use yu_syntax::SyntaxKind as K;
    let unsupported = "case 41: x:((int,))->x";
    let issue = compile(unsupported).err().expect(unsupported);
    assert_eq!(issue.cause, Cause::Unsupported(K::TypeExpression));
    assert_eq!(&unsupported[issue.range], "((int,))");
    // Neither grouping nor scalar case support changes the meaning of
    // an arrow or applied type.
    for source in ["case 41: x:((int->int))->x", "case 41: x:((list int))->x"] {
        assert!(compile(source).is_err(), "{source}");
    }
}

#[test]
fn grouping_preserves_scalar_annotation_and_its_subject() {
    let src = "pub choose n = case n:\n    ((value: int)) -> value\nchoose 41";
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, [("choose".into(), Some("int -> int".into()))]);
    assert_eq!(run(src).0, ["41"]);

    let (roots, out) =
        run("case {say 1; 41}:\n    ((n: float)) if {say 2; n > 80.0} -> 87\n    n -> n+1");
    assert_eq!(roots, ["42"]);
    assert_eq!(out, "1\n2\n");

    let dead = "case 41:\n    _ -> 0\n    ((value: str)) -> 1";
    assert_eq!(compile(dead).err().unwrap().cause, Cause::InconsistentTypes);
    assert!(compile("case 41:\n    (value: int,) -> value\n    _ -> 0").is_err());
}

#[test]
fn singleton_tuple_binders_project_the_element() {
    for pattern in ["(n,)", "((n,))", "(((n,)))"] {
        let src = format!("pub pick pair = case pair:\n    {pattern} -> n\npick (41,)");
        let (_, types) = Prelude::standard()
            .unwrap()
            .inspect_script(src.clone().into())
            .unwrap();
        assert_eq!(types, [("pick".into(), Some("('a,) -> 'a".into()))]);
        assert_eq!(run(&src).0, ["41"]);
    }
    assert_eq!(run("case ((41,),): ((n,),) -> n").0, ["41"]);
    assert_eq!(run("case (41,): (n,) if n == 41 -> n, _ -> 0").0, ["41"]);
    assert_eq!(
        run("case (41,): (n,) as whole -> (n, whole)").0,
        ["(41, (41,))"]
    );
    assert_eq!(run("case (41,): (0,) | (41,) -> 1, _ -> 0").0, ["1"]);
    assert!(compile("case 41: (n,) -> n, _ -> 0").is_err());

    let alias = "pub both pair = case pair:\n    ((n,)) as whole -> (n, whole)\nboth (41,)";
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(alias.into())
        .unwrap();
    assert_eq!(
        types,
        [("both".into(), Some("('a,) -> ('a, ('a,))".into()))]
    );
    assert_eq!(run(alias).0, ["(41, (41,))"]);
}

#[test]
fn grouping_keeps_the_tuple_column_for_dynamic_variant_matching() {
    let src = "pub get (active:bool) =
    my v = if active: opt::just 41 else: opt::nil
    case (v,):
        ((opt::just n,)) -> n
        _ -> 0
get true
get false";
    assert_eq!(run(src).0, ["41", "0"]);
}

#[test]
fn grouping_whole_nominal_arms_preserves_their_payloads_and_effects() {
    let source = include_str!("fixtures/grouped-nominal-case.yu");
    assert_eq!(run(source).1, "20.5\n20.5\n20.5\n9\n(0.0, 20.5, 0.0)\n0\n");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("plain".into(), Some("() -> float".into())),
            ("grouped".into(), Some("() -> float".into())),
            ("typed".into(), Some("() -> float".into())),
            ("half".into(), Some("bool -> [out] float".into())),
            ("dormant".into(), Some("() -> [out] int".into())),
        ]
    );
}

#[test]
fn grouping_whole_nominal_arms_does_not_hide_checks() {
    for source in [
        "pub f()=case opt::just 41: ((opt::just (n:bool)))->0, _->1\nf()",
        "pub f()=case opt::just 41: ((opt::just n))->0, ((opt::just (n:bool)))->1, _->2\nsay 3",
        "pub f()=case opt::nil: ((opt::nil))->0, ((opt::just (n:int)))->{my wrong:int=true;wrong}\nsay 3",
    ] {
        let err = compile(source).err().expect(source);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{source}: {err:?}");
    }
    let missing = "pub f()=case opt::nil: ((opt::nil))->0, ((opt::just (n:int))) if n>0->n\nf()";
    assert_eq!(
        compile(missing).err().expect(missing).cause,
        Cause::NonExhaustiveCase
    );
    // The same parentheses with a comma form a tuple pattern, and
    // are not another way to write an arm of the original enum.
    assert!(compile("case opt::just 41: (opt::just n,) -> n, _ -> 0").is_err());
}

#[test]
fn grouping_whole_nominal_arms_retains_unresolved_role_constraints() {
    // A function's unused Add requirement can remain generalized. The
    // same constraint is checked at a call, irrespective of grouping.
    for body in [
        "pub f()=case opt::nil: opt::nil->0, opt::just (n:int)->true+1",
        "pub f()=case opt::nil: ((opt::nil))->0, ((opt::just (n:int)))->true+1",
    ] {
        let unused = format!("{body}\nsay 3");
        let (_, types) = Prelude::standard()
            .unwrap()
            .inspect_script(unused.clone().into())
            .unwrap();
        assert_eq!(
            types,
            [(
                "f".into(),
                Some("() -> ('a | int | bool) where ('a | int | bool): Add".into())
            )],
            "{body}"
        );
        assert_eq!(run(&unused).1, "3\n");
        let invoked = format!("{body}\nsay: f()");
        let err = compile(&invoked).err().expect(&invoked);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{body}: {err:?}");
    }
}

#[test]
fn unary_nominal_case_payload_annotations_check_even_unselected_arms() {
    let dead = |body| {
        format!(
            "pub f () = case opt::nil:\n    opt::nil -> 0\n    opt::just (n: int) -> {body}\nf()"
        )
    };
    assert_eq!(
        compile(&dead("missing")).err().unwrap().cause,
        Cause::Unknown("missing".into())
    );
    assert_eq!(
        compile(&dead("true + 1")).err().unwrap().cause,
        Cause::InconsistentTypes
    );
    let src = dead("{say n; 1}");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.clone().into())
        .unwrap();
    assert_eq!(types, [("f".into(), Some("() -> [out] int".into()))]);
    assert_eq!(run(&src), (vec!["0".into()], String::new()));

    let guarded = src.replace("(n: int) ->", "(n: int) if n > 0 ->");
    assert_eq!(
        compile(&guarded).err().unwrap().cause,
        Cause::NonExhaustiveCase
    );

    let live = "pub f () = case opt::just 41:
    opt::just (n: float) -> n / 2.0
    _ -> 0.0
f()";
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(live.into())
        .unwrap();
    assert_eq!(types, [("f".into(), Some("() -> float".into()))]);
    assert_eq!(run(live).0, ["20.5"]);
    let wrong = live.replace("n: float", "n: str").replace("n / 2.0", "0.0");
    assert_eq!(
        compile(&wrong).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn nominal_payload_annotation_keeps_guard_effect_out_of_the_unselected_runtime_arm() {
    let src = "pub half (choose: bool) = case (if choose: opt::just 41 else: opt::nil):
    opt::just ((n: float)) if {say 9; n > 20.0} -> n / 2.0
    _ -> 0.0
(half(false), half(true), half(false))";
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, [("half".into(), Some("bool -> [out] float".into()))]);
    assert_eq!(run(src), (vec!["(0.0, 20.5, 0.0)".into()], "9\n".into()));
}

#[test]
fn nominal_payload_annotations_keep_body_effect_on_the_returned_arrow() {
    let src = r#"pub make () = case opt::nil:
    opt::nil -> \() -> 0
    opt::just (n: int) -> \() -> {say n; 1}
my g = make()
(g(), g())"#;
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [("make".into(), Some("() -> () -> [out] int".into()))]
    );
    assert_eq!(run(src), (vec!["(0, 0)".into()], String::new()));
}

#[test]
fn tuple_or_coverage_preserves_correlations_between_columns() {
    let source = "my f(a:bool,b:bool) = case (a,b):
    ((true,true)|(false,false)) -> 1
    (true,false)|(false,true) -> 2
(f(true,true),f(true,false),f(false,true),f(false,false))";
    assert_eq!(run(source).0, ["(1, 2, 2, 1)"]);

    let source = "my f(a:int,b:bool) = case (a,b):
    (..-1,true)|(0..,false) -> 1
    (..-1,false)|(0..,true) -> 2
(f(-1,true),f(0,false),f(-1,false),f(0,true))";
    assert_eq!(run(source).0, ["(1, 1, 2, 2)"]);

    for source in [
        "my f(a:bool,b:bool) = case (a,b): (true,true)|(false,false) -> 1
f(true,true)",
        "my f(a:bool,b:bool) = case (a,b):
    (true,true)|(false,false) if true -> 1
    (true,false)|(false,true) -> 2
f(true,true)",
    ] {
        assert_eq!(
            compile(source).err().unwrap().cause,
            Cause::NonExhaustiveCase,
            "{source}"
        );
    }
}

#[test]
fn tuple_or_coverage_does_not_retry_a_guard_or_rebind_its_names() {
    let source = "my f(a:bool,b:bool) = case (a,b):
    (true,x)|(x,true) if ({say x; false}) -> 1
    (true,true)|(false,false) -> 2
    (true,false)|(false,true) -> 3
(f(true,false),f(false,true),f(false,false),f(true,true))";
    assert_eq!(
        run(source),
        (vec!["(3, 3, 2, 2)".into()], "false\nfalse\ntrue\n".into())
    );
}

#[test]
fn tuple_or_publishes_the_scheme_for_the_joined_bindings() {
    let source = "pub pick(a,b) = case (a,b):
    (true,x)|(x,true) if x -> true
    _ -> false
(pick(true,false),pick(true,true))";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types,
        [("pick".into(), Some("bool -> bool -> bool".into()))]
    );
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["(false, true)"]);

    let source = "pub classify(a,b) = case (a,b):
    (true,true)|(false,false) -> 1
    (true,false)|(false,true) -> 2
(classify(true,false),classify(false,false))";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types,
        [("classify".into(), Some("bool -> bool -> int".into()))]
    );
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["(2, 1)"]);
}

#[test]
fn tuple_or_joins_heterogeneous_binders_before_a_guard_or_body() {
    let grouped = "pub pick(a,b) = case (a,b):
    (true,x)|(x,0) -> x
    _ -> false
(pick(true,5),pick(false,0),pick(false,7))";
    let separate = grouped.replace("(true,x)|(x,0) -> x", "(true,x) -> x\n    (x,0) -> x");
    let prelude = Prelude::standard().unwrap();
    let (script, grouped_types) = prelude.inspect_script(grouped.into()).unwrap();
    let (_, separate_types) = prelude.inspect_script(separate.into()).unwrap();
    assert_eq!(grouped_types, separate_types);
    assert_eq!(
        grouped_types,
        [(
            "pick".into(),
            Some("('a & bool) -> ('b & int) -> ('a | 'b | bool)".into())
        )]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        ["(5, false, false)"]
    );
    let dead = "pub pick(a:bool,b:int) = case (a,b):
    (true,x)|(x,0) if x -> true
    _ -> false
0";
    assert_eq!(compile(dead).err().unwrap().cause, Cause::InconsistentTypes);
}

#[test]
fn structural_tag_payloads_have_one_binding_per_name_on_each_path() {
    for source in [
        "case (:pt (1,2)): :pt (x,x) -> x",
        "case (:pt (1,(2,3))): :pt (x,(y,x)) -> x",
        "case (:pt (1,(2,3,4))): :pt (x,(x,y,y)) -> x",
        "case (:pt {a:1,b:2}): :pt {a:x,b:x} -> x",
        "case (:pt (1,2)): _ -> 0, :pt (x,x) -> x",
        "case (:other 9): :outer (:pt (x,x)) -> x, :other y -> y",
        "case (:other 9): :pt (x,x) if false -> x, :other y -> y",
        "our unused() = case (:pt (1,2)): :pt (x,x) -> x\n3",
    ] {
        let error = compile(source).err().expect(source);
        assert_eq!(error.cause, Cause::Duplicate("x".into()), "{source}");
        let second = source.match_indices('x').nth(1).unwrap().0;
        assert_eq!(error.range, second..second + 1, "{source}");
    }
    let alias = "case (:pt (1,2)): :pt ((x,y) as x) -> x";
    let error = compile(alias).err().unwrap();
    assert_eq!(error.cause, Cause::Duplicate("x".into()));
    assert_eq!(alias[error.range].trim(), "as x");

    let mismatch = "case (:other 9): :pt ((x,_) | (_,y)) -> 1, :other y -> y";
    assert_eq!(
        compile(mismatch).err().unwrap().cause,
        Cause::AlternativeBindings
    );
    assert_eq!(run(&mismatch.replace("(_,y)", "(_,x)")).0, ["9"]);
    assert_eq!(
        run("case (:other 9): :pt (true,true) -> 1, :other y -> y").0,
        ["9"]
    );
    assert_eq!(
        run("my x=100\ncase (:pt (1,2)): :pt (x,y) if {say x; false} -> x, :pt (x,y) -> y\nx"),
        (vec!["2".into(), "100".into()], "1\n".into())
    );
}

#[test]
fn a_labeled_structural_case_stays_with_its_existing_checker() {
    // A declaration can enter alias prechecking before the live case. The
    // new ordinary structural-payload pass must not intercept a labeled one.
    let source = "our keep() = case 'go (:pt (1,2)): :pt (a,a) as row -> a\nkeep()";
    assert!(matches!(
        compile(source).err().unwrap().cause,
        Cause::Unsupported(_)
    ));
}

#[test]
fn structural_record_spreads_share_the_binding_path_of_the_fields() {
    for source in [
        "my a=(:s {a:1,b:2})\ncase a: :s {a:x,..x}->1, _->0",
        "my a=(:t {a:1,b:2})\ncase a: :s {a:x,..x}->1, _->0",
        "my a=(:s {a:1,b:2})\ncase a: :s {..x,a:x}->1, _->0",
        "my a=(:s {a:1,b:2})\ncase a: :s {a:x,..{b:x}}->1, _->0",
        "my a=(:s ({a:1,b:2},9))\ncase a: :s ({a:y,..x},x)->1, _->0",
    ] {
        let error = compile(source).err().expect(source);
        let second = source.match_indices('x').nth(1).unwrap().0;
        assert_eq!(error.cause, Cause::Duplicate("x".into()), "{source}");
        assert_eq!(error.range, second..second + 1, "{source}");
    }
    let alias = "my a=(:s {a:1,b:2})\ncase a: :s ({..x} as x)->1, _->0";
    let error = compile(alias).err().expect(alias);
    assert_eq!(error.cause, Cause::Duplicate("x".into()));
    assert_eq!(alias[error.range].trim(), "as x");

    let separate = "my a=(:s {a:1,b:2})\ncase a: :s {a:x,..all} if false->(0,0), :s {a:x,..all}->(x,all.b), _->(0,0)";
    assert_eq!(run(separate).0, ["(1, 2)"]);
}

#[test]
fn sole_rest_parameter_requires_a_list_without_a_length_test() {
    let program = include_str!("fixtures/rest-list-parameter.yu");
    assert_eq!(run(program).1, "[]\n[1, 2]\n[3, 4]\n19\n7\n17\n42\n");

    for src in [
        "our f ([..]) = 1\nsay: f 8",
        "our f ([.._]) = 1\nsay: f false",
        "my f = \\([..items]) -> items\nsay: f 4",
        "our f ([..xs]:list int) = xs\nsay: f [false]",
        "our f ([first,..xs]) = xs\nsay: f [1,2]",
        "our f ([..xs,last]) = xs\nsay: f [1,2]",
        "our f ([..xs,..ys]) = 1\nsay: f []",
        "our f ([..nil]) = 1\nsay: f []",
        "our f ([..true]) = 1\nsay: f []",
        "enum color = red | blue\nuse color::*\nour f ([..red]) = 1\nsay: f []",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn sole_rest_parameter_open_annotations_match_plain_arguments() {
    for pat in ["xs", "[..xs]"] {
        let source = format!("our keep ({pat}:list 'a) (x:'a)=(xs,x)\nsay: keep [1,2] false");
        assert_eq!(run(&source).1, "([1, 2], false)\n");
        let source = format!("our keep ({pat}:list _)=xs\nsay: keep []\nsay: keep [1,2]");
        assert_eq!(run(&source).1, "[]\n[1, 2]\n");
    }
}

#[test]
fn nested_rest_binding_retains_the_input_and_checks_every_projection() {
    let program = include_str!("fixtures/nested-list-bindings.yu");
    assert_eq!(
        run(program).1,
        "([], 1)\n([2, 3], 4)\n([5, 6], 7)\n17\n42\n19\n([8, 9], [8, 9])\n"
    );
    for src in [
        "our f (([..], x)) = x\nsay: f (false, 7)",
        "our f ({items: [.._]}) = 1\nsay: f {items: 8,}",
        "our f (([x,..ys], z)) = z\nsay: f ([2],3)",
        "our f (([..x], x)) = x\nsay: f ([2],3)",
        "our f (([..xs]:list int, y)) = y\nsay: f ([false],7)",
        "our f (([..xs], y)) = xs\nsay: f (1,7)",
        "my [..xs] = 42\nsay: xs",
        "my [x,..xs] = [1,2]\nsay: xs",
        "our bad () = {my [x] = [1]; x}\nsay 7",
        "our bad () = {my [.._] = 3; 1}\nsay 7",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn typed_tuple_case_checks_each_projected_component() {
    let source = include_str!("fixtures/typed-tuple-case.yu");
    assert_eq!(run(source).1, "41\n1\n41.0\n42\n(41.0, (41, true))\n41\n");
    let lib = Prelude::standard().unwrap();
    let body = "pub f () = case (41,true):\n    (n:int,b:bool) -> n\n    (m:str,_) -> 0\n";
    for source in [
        body.to_owned(),
        format!("{body}f()"),
        "case (41,true): (n:bool,_) -> 0, _ -> 1".into(),
        "case (41,true): (n:int,true) if true -> n, (n:int,false) -> n".into(),
    ] {
        let expected = if source.contains("if true") {
            Cause::NonExhaustiveCase
        } else {
            Cause::InconsistentTypes
        };
        assert_eq!(
            lib.compile_script(source.clone().into())
                .err()
                .unwrap()
                .cause,
            expected,
            "{source}"
        );
        assert!(lib.inspect_script(source.into()).is_err());
    }
    assert_eq!(
        compile("case (41,true): (n:int,n:bool) -> n")
            .err()
            .unwrap()
            .cause,
        Cause::Duplicate("n".into()),
    );
}

#[test]
fn written_scalar_formal_domains_require_total_patterns() {
    for (source, leaf) in [
        ("our f(0:int) = 7\n3", "0"),
        ("our f = \\(0:int) -> 7\n3", "0"),
        ("our f (true:bool) = 7\n3", "true"),
        ("our f = \\(false:bool) -> 7\n3", "false"),
        ("our f((0):int) = 7\n3", "0"),
        ("our f = \\((0):int) -> 7\n3", "0"),
        ("our outer() = { my f = \\(0:int) -> 7; 2 }\n3", "0"),
        (
            "our f(0:int) = 7\nour ignore (f: never -> int) = 7\nignore f",
            "0",
        ),
        // §3.4. The formal decides, not a use at an empty type.
        (
            "our f(0) = 7\nour ignore (f: never -> int) = 7\nignore f",
            "0",
        ),
        (
            "our f = \\(0) -> 7\nour ignore (f: never -> int) = 7\nignore f",
            "0",
        ),
        (
            "our f = \\(0:int) -> 7\nour ignore (f: never -> int) = 7\nignore f",
            "0",
        ),
    ] {
        let e = compile(source).err().expect(source);
        assert_eq!(e.cause, Cause::RefutableParameter, "{source}: {e:?}");
        assert_eq!(&source[e.range], leaf);
    }
    for source in [
        "our f(0:never) = 7\n3",
        "our f = \\(0:never) -> 7\n3",
        "our f((0:int, x:never)) = 7\n3",
        "our f = \\(0:int, x:never) -> 7\n3",
        "our f = \\(true | false:bool) -> 7\n3",
        "enum int = custom\nour f(0:int) = 7\n3",
        "struct int {x:bool}\nour f = \\(0:int) -> 7\n3",
        "mod m:\n    struct int {x:bool}\n    pub f(0:int)=7\n3",
        "mod m:\n    pub struct int {x:bool}\nuse m::int\nour f(0:int) = 7\n3",
        "enum choice = true | false\nuse choice::*\nour f (true:bool) = 7\n3",
        "our f (x:int) = x\nf 3",
        "our f = \\(x:bool) -> 3\nf true",
        "my v=0\ncase v: 0 -> 3, _ -> 7",
    ] {
        let program = compile(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        assert!(program.run(&mut Vec::new(), 100).is_ok(), "{source}");
    }
}

#[test]
fn resolved_scalar_aliases_and_finite_literal_formals_require_total_patterns() {
    let cases: Vec<(String, String)> =
        serde_json::from_str(include_str!("fixtures/written-scalar-formals.json")).unwrap();
    let lib = Prelude::standard().unwrap();
    for (source, leaf) in cases {
        let error = lib
            .compile_script(source.clone().into())
            .err()
            .expect(&source);
        assert_eq!(
            error.cause,
            Cause::RefutableParameter,
            "{source}: {error:?}"
        );
        assert_eq!(&source[error.range], leaf);
        let inspected = lib
            .inspect_script(source.clone().into())
            .err()
            .expect(&source);
        assert_eq!(inspected.cause, Cause::RefutableParameter, "{source}");
    }

    for (source, stdout) in [
        ("our f(1..:never)=7\nsay 3", "3\n"),
        ("our f(\"\":never)=7\nsay 3", "3\n"),
        ("our f((\"x\":str, x:never))=7\nsay 3", "3\n"),
        ("type flag = bool\nour f(x:flag)=x\nsay: f false", "false\n"),
        ("type text = str\nour f(x:text)=x\nsay: f \"a\"", "a\n"),
        (
            "type flag = bool\nour f = \\(true | false:flag) -> 7\nsay 3",
            "3\n",
        ),
        ("say: case \"x\": \"x\" -> 3, _ -> 7", "3\n"),
        ("say: case 1: 1.. -> 3, _ -> 7", "3\n"),
    ] {
        assert_eq!(run(source).1, stdout, "{source}");
    }

    // These names do not denote the builtin domain or builtin Boolean
    // literal at the written location. Test only the narrow diagnostic,
    // not whether unrelated pattern checks currently accept the source.
    for source in [
        "type scalar = int\nmod m:\n    struct scalar {x:bool}\n    pub f(1..:scalar)=7\nsay 3",
        "type text = str\nmod m:\n    struct text {x:bool}\n    pub f(\"x\":text)=7\nsay 3",
        "enum choice = true | false\nuse choice::*\ntype flag = bool\nour f(true:flag)=7\nsay 3",
    ] {
        if let Err(error) = compile(source) {
            assert_ne!(error.cause, Cause::RefutableParameter, "{source}");
        }
    }
}

#[test]
fn whole_written_scalar_domains_reject_literal_tests_of_other_kinds() {
    let cases: Vec<(String, String)> = serde_json::from_str(include_str!(
        "fixtures/scalar-formal-domain-mismatches.json"
    ))
    .unwrap();
    let lib = Prelude::standard().unwrap();
    for (source, leaf) in cases {
        for error in [
            lib.compile_script(source.clone().into()).err(),
            lib.inspect_script(source.clone().into()).err(),
        ] {
            let error = error.expect(&source);
            assert_eq!(error.cause, Cause::RefutableParameter, "{source}");
            assert_eq!(&source[error.range], leaf, "{source}");
        }
    }
    let controls: Vec<(String, String, bool)> =
        serde_json::from_str(include_str!("fixtures/scalar-formal-domain-controls.json")).unwrap();
    for (source, stdout, _) in controls {
        assert_eq!(run(&source).1, stdout, "{source}");
    }
}

#[test]
fn aliases_of_total_scalar_formals_keep_both_bindings() {
    let source = include_str!("fixtures/total-scalar-as-formals.yu");
    assert_eq!(run(source).1, "42\nfalse\n");
}

#[test]
fn typed_record_case_checks_each_projected_field() {
    let source = include_str!("fixtures/typed-record-case.yu");
    assert_eq!(run(source).1, "41.0\n1\n41.0\n42\n(41.0, 41, true)\n41\n");
    let lib = Prelude::standard().unwrap();
    let body = "pub f () = case {x:41,}:\n    {x:(n:int)} -> n\n    {x:(m:str)} -> 0\n";
    for source in [
        body.to_owned(),
        format!("{body}f()"),
        "our f () = case {x:41,}:\n    {x:(n:int)} -> n\n    {x:(m:str)} -> 0\nsay 3".into(),
        "case {x:41,}: {x:(n:bool)} -> 0, _ -> 1".into(),
        "our f()=case {x:41,}:\n    {y:(n:int)} if true -> {my v:bool=n; 0}\n    _ -> 1\nsay 3"
            .into(),
    ] {
        let error = lib
            .compile_script(source.clone().into())
            .err()
            .expect(&source);
        assert_eq!(error.cause, Cause::InconsistentTypes, "{source}: {error:?}");
        assert!(lib.inspect_script(source.into()).is_err());
    }
    assert_eq!(
        compile("case {x:41,b:true}: {x:(n:int), b:true} if true -> n, {x:(n:int), b:false} -> n")
            .err()
            .unwrap()
            .cause,
        Cause::NonExhaustiveCase
    );
    assert_eq!(
        compile("case {x:41,b:true}: {x:(n:int),b:(n:bool)} -> n")
            .err()
            .unwrap()
            .cause,
        Cause::Duplicate("n".into())
    );
}

#[test]
fn many_annotated_record_fields_share_the_original_input() {
    let fields = (0..32)
        .map(|i| format!("p{i}:{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let binders = (0..32)
        .map(|i| format!("p{i}:(v{i}:float)"))
        .collect::<Vec<_>>()
        .join(",");
    let source =
        format!("say: case {{{fields}}}:\n    {{{binders}}} as whole -> (v0,v31,whole.p31)");
    assert_eq!(run(&source).1, "(0.0, 31.0, 31)\n");
}

#[test]
fn catch_all_arms_accept_opaque_lists_functions_and_nominal_records() {
    let src = r#"struct item {a:int}
our pass(x:any)=case x: value -> value
our drop(x:any)=case x: _ -> 4
pass [1,2]
pass [(1,true)]
drop []
drop (\x -> x)
drop (item {a:3})"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("pass".into(), Some("any -> any".into())),
            ("drop".into(), Some("any -> int".into())),
        ]
    );
    assert_eq!(
        code.run(&mut Vec::new(), 100).unwrap(),
        ["[1, 2]", "[(1, true)]", "4", "4", "4"]
    );
    assert_eq!(
        compile("our bad(x:any)=case x: y -> y[0]")
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_whole_subject_binding_preserves_the_value_and_runs_effects_once() {
    let src = r#"case {say "seen"; [2,3]}: xs -> xs[0]+xs[1]
case [(1,true)]: xs -> xs[0].1
case [1,2]: y if false -> 0, xs -> xs[1]
case (\x -> x+1): f -> f 1"#;
    let (values, log) = run(src);
    assert_eq!(values, ["5", "true", "2", "2"]);
    assert_eq!(log, "seen\n");
    assert_eq!(
        compile("case [1,2]: y if false -> 0").err().unwrap().cause,
        Cause::NonExhaustiveCase
    );
    assert!(compile("case [1,2]: y:int -> y").is_err());
}

#[test]
fn grouped_sole_rest_binders_preserve_the_entire_list() {
    let program = include_str!("fixtures/grouped-rest-list-parameter.yu");
    assert_eq!(
        run(program).1,
        "[]\n[1, 2]\n[3, 4]\n19\n7\n17\n[5, 6]\n([8, 9], 42)\n"
    );
    for source in [
        "our f ([..(xs)]) = xs\nsay: f 8",
        "our f ([..(_)]) = 1\nsay: f false",
        "our f ([..(xs)]:list int) = xs\nsay: f [false]",
        "our f ([..(xs,)]) = xs\nsay: f []",
        "our f ([..(true)]) = 1\nsay: f []",
        "our f ([..(nil)]) = 1\nsay: f []",
        "enum color = red | blue\nuse color::*\nour f ([..(red)]) = 1\nsay: f []",
    ] {
        assert!(compile(source).is_err(), "{source}");
    }
}

#[test]
fn written_record_formal_defaults_require_optional_fields() {
    let lib = Prelude::standard().unwrap();
    assert_eq!(
        run(include_str!("fixtures/optional-record-formals.yu")).1,
        "0\n7\n1\n2\n3\n8\n4\n9\n"
    );
    for declaration in [
        "pub f ({a=0}: {a:int})=a",
        "pub f (({a=0} as whole): ({a:int}))=a",
        "type fields={a:int}\npub f ({a=0}: fields)=a",
        r"pub f = \({a=0}: {a:int}) -> a",
    ] {
        for tail in ["", "\nsay: f {a:3,}"] {
            let source = format!("{declaration}{tail}");
            for issue in [
                lib.compile_script(source.clone().into())
                    .err()
                    .expect(&source),
                lib.inspect_script(source.clone().into())
                    .err()
                    .expect(&source),
            ] {
                assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}");
                assert_eq!(&source[issue.range], "a=0", "{source}");
            }
        }
    }
}

#[test]
fn record_formal_defaults_use_the_declared_product_path() {
    assert_eq!(
        run(include_str!("fixtures/nested-record-formals.yu")).1,
        "80\n7\n83\n9\n82\n83\n(6, 84)\n"
    );
    let lib = Prelude::standard().unwrap();
    for (decl, arg) in [
        ("pub f ({cfg:{a=0}}: {cfg:{a:int}})=a", "{cfg:{a:7,},}"),
        ("pub f (({a=0}, x): ({a:int},int))=a", "({a:7,},2)"),
        ("pub f (({a=0},): ({a:int},))=a", "({a:7,},)"),
        (r"pub f = \((n,{a=0}): (int,{a:int})) -> a", "(2,{a:7,})"),
        ("pub f {cfg:(({a=0} as rec): {a:int})}=a", "{cfg:{a:7,},}"),
        ("pub f (({a=0}: {a:int}), x)=a", "({a:7,},2)"),
        (
            "type config={a:int}\npub f ({cfg:{a=0}}: {cfg:config})=a",
            "{cfg:{a:7,},}",
        ),
        (
            "pub f ({xs:({a=0}, x)}: {xs:({a:int},int)})=a",
            "{xs:({a:7,},2),}",
        ),
    ] {
        for source in [decl.to_owned(), format!("{decl}\nsay: f {arg}")] {
            for issue in [
                lib.compile_script(source.clone().into())
                    .err()
                    .expect(&source),
                lib.inspect_script(source.clone().into())
                    .err()
                    .expect(&source),
            ] {
                assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}");
                assert_eq!(&source[issue.range], "a=0", "{source}");
            }
        }
    }
}

#[test]
fn nominal_payload_names_are_checked_in_unselected_and_unused_arms() {
    let lib = Prelude::standard().unwrap();
    assert_eq!(
        run(include_str!("fixtures/nominal-payload-binding-paths.yu")).1,
        "7\n8\n7\n8\n0\n9\n"
    );
    // Each pattern contains its own lexical interface, even if its
    // constructor is never selected or the function is never called.
    for (decl, use_site) in [
        (
            "pub f (x:opt int) = case x:\n    _ -> 0\n    opt::just (a | b) -> 1",
            "\nsay: f (just 2)",
        ),
        (
            "pub f (x:opt int) = case x:\n    opt::just (a | b) -> 1\n    _ -> 0",
            "\nsay: f (just 2)",
        ),
        (
            "enum msg = number int\npub f (x:msg) = case x:\n    _ -> 0\n    msg::number (a | b) -> 1",
            "\nsay: f (msg::number 2)",
        ),
        (
            "pub f (x:opt (opt int)) = case x:\n    _ -> 0\n    opt::just (opt::just (a | b)) -> 1",
            "\nsay: f (just (just 2))",
        ),
        (
            "pub f (x:opt int) = case x:\n    _ -> 0\n    just (a | b) -> 1",
            "\nsay: f (just 2)",
        ),
        (
            "my q = case (just 2):\n    _ -> 0\n    opt::just (a | b) -> 1",
            "\nsay: q",
        ),
    ] {
        for src in [decl.to_owned(), format!("{decl}{use_site}")] {
            for issue in [
                lib.compile_script(src.clone().into()).err().expect(&src),
                lib.inspect_script(src.clone().into()).err().expect(&src),
            ] {
                assert_eq!(issue.cause, Cause::AlternativeBindings, "{src}");
                assert_eq!(src[issue.range].trim(), "a | b", "{src}");
            }
        }
    }
    let duplicate = "case (just 2): _ -> 0, opt::just (a as a) -> 1";
    for issue in [
        lib.compile_script(duplicate.into()).err().unwrap(),
        lib.inspect_script(duplicate.into()).err().unwrap(),
    ] {
        assert_eq!(issue.cause, Cause::Duplicate("a".into()));
        assert_eq!(duplicate[issue.range].trim(), "as a");
    }
}
