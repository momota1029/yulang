//! The terminal boundary is outside all user-installed handlers.
use super::*;
use yu_core::effect::infer::Row;

fn outputs(src: &str, expected: &[&str], stdout: &str) {
    let mut buf = Vec::new();
    assert_eq!(compile(src).run(&mut buf, 128).unwrap(), expected, "{src}");
    assert_eq!(buf, stdout.as_bytes(), "{src}");
}

#[test]
fn the_bundled_definitions_have_open_schemes_even_when_unused() {
    check(
        r#"our write s=out::write s
our plain s=print s
our line s=println s
our log x=say x
our show_it x=x.show
our method x=x.say
our twice x={log x; x.say; x}
our mapped xs=xs.fold () (\s x -> say x)
our choose c x=say (if c: x else: 2)
our fixed (x:int)=say x"#,
        &[
            ("write", "str -> [out] ()"),
            ("plain", "str -> [out] ()"),
            ("line", "str -> [out] ()"),
            ("log", "'a -> [out] () where 'a: Display"),
            ("show_it", "'a -> str where 'a: Display"),
            ("method", "'a -> [out] () where 'a: Display"),
            ("twice", "'a -> [out] 'a where 'a: Display"),
            (
                "mapped",
                "'a -> [out] () where 'a: Fold(item = 'b), 'b: Display",
            ),
            ("choose", "bool -> 'a -> [out] () where ('a | int): Display"),
            ("fixed", "int -> [out] ()"),
        ],
    );
}

#[test]
fn a_local_printing_function_or_field_cannot_replace_a_resolved_dependency() {
    let src = "our log x=say x
our pp x=x.say
our println x=9
(log 1,pp 2,println 3,{show:5,}.show)";
    outputs(src, &["((), (), 9, 5)"], "1\n2\n");
    // §7.6 gives the whole record a standard Display. The field is
    // still selected directly, but cannot replace the generic dictionary.
    let src = "our f x=x.show\nf {show:1,}\n{show:1,}.show";
    check(src, &[("f", "'a -> str where 'a: Display")]);
    outputs(src, &[r#""{show: 1}""#, "1"], "");
}

#[test]
fn explicit_display_uses_the_role_even_when_the_struct_has_a_show_field() {
    let source = r#"struct counter {show:int} with:
    impl Display:
        pub c.show = "count=%{c.show}"
struct label {name:str}
impl Display label:
    pub l.show = "label=%{l.name}"
my x = counter {show:7,}
my y = label {name:"q",}
my emit a = say a
emit x
emit y
emit 4
x.say
say: "%{x}"
say: x.show
say: y.show
say: {show:1,}"#;
    outputs(
        source,
        &["()", "()", "()", "()", "()", "()", "()", "()"],
        "count=7\nlabel=q\n4\ncount=7\ncount=7\n7\nlabel=q\n{show: 1}\n",
    );
}

#[test]
fn a_shared_say_site_never_reuses_one_of_several_different_displays() {
    let src = r#"struct counter {n:int} with:
    impl Display:
        pub c.show = "count=%{c.n}"
my emit x = say x
emit 7
emit: counter {n:8,}
emit "last""#;
    let result = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["run", "-e", src])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"7\ncount=8\nlast\n");
}

#[test]
fn explicit_display_checks_purity_result_and_receiver_identity() {
    let p = Prelude::standard().unwrap();
    for src in [
        "struct x {i:int} with:\n    impl Display:\n        pub a.show = a.i\nsay: x {i:1,}",
        "struct x {i:int} with:\n    impl Display:\n        pub a.show =\n            say a.i\n            \"x\"\nsay: x {i:1,}",
        "struct x {i:int}\nimpl Display x:\n    pub a.show = \"x\"\nimpl Display x:\n    pub a.show = \"y\"\nsay: x {i:1,}",
        "struct x {i:int}\nimpl Display x:\n    pub a.show = \"x\"\nstruct y {i:int}\nsay: y {i:1,}",
        "struct y {i:int} with:\n    pub a.show = \"y\"\nsay: y {i:1,}",
        "role Other 'a:\n    pub a.show: str\nstruct x {i:int}\nimpl Other x:\n    pub a.show = \"x\"\nsay: x {i:1,}",
    ] {
        assert!(p.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn unused_named_record_display_checks_the_direct_receiver() {
    let p = Prelude::standard().unwrap();
    for name in ["show", "say"] {
        for root in ["7", "bad()"] {
            let source =
                format!("struct hidden {{x:int}}\npub bad() = (hidden {{x:1,}}).{name}\n{root}");
            for err in [
                p.inspect_script(source.as_str().into())
                    .err()
                    .expect(&source),
                p.compile_script(source.as_str().into())
                    .err()
                    .expect(&source),
            ] {
                assert_eq!(
                    err.cause,
                    Cause::Unsupported(yu_syntax::SyntaxKind::FieldTail)
                );
                assert_eq!(&source[err.range], format!(".{name}"));
            }
        }
    }
    outputs(
        "struct mine {show:int,say:int}
pub first() = (mine {show:3,say:4,}).show
pub second() = (mine {show:3,say:4,}).say
(first(),second())",
        &["(3, 4)"],
        "",
    );
    outputs(
        "struct mine {x:int} with:
    our s.show = s.x.show
pub good() = (mine {x:1,}).show
good()",
        &[r#""1""#],
        "",
    );
    outputs(
        "struct mine {x:int}
pub good() = ({inside:mine {x:1,},}).show
good()",
        &[r#""{inside: mine { x: 1 }}""#],
        "",
    );
    outputs(
        "enum fruit:\n    pear\nfruit::pear.show",
        &[r#""pear""#],
        "",
    );
    check(
        "pub show_it x = x.show",
        &[("show_it", "'a -> str where 'a: Display")],
    );
}

#[test]
fn unused_display_of_a_direct_written_structure_formal_is_rejected() {
    for member in [".show", ".say"] {
        let header = format!("struct item {{n:int}}\npub f(x:item) = x{member}");
        let dormant = format!("{header}\n7");
        let called = format!("{header}\nf(item {{n:1,}})");
        let at = header.find(member).unwrap();
        let p = Prelude::standard().unwrap();
        for source in [&dormant, &called] {
            for error in [
                p.inspect_script(source.as_str().into())
                    .err()
                    .expect(source),
                p.compile_script(source.as_str().into())
                    .err()
                    .expect(source),
            ] {
                assert_eq!(
                    error.cause,
                    Cause::Unsupported(yu_syntax::SyntaxKind::FieldTail)
                );
                assert_eq!(error.range, at..at + member.len());
            }
        }
        let mut cli = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(["check", "--types", "-"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(cli.stdin.take().unwrap(), "{dormant}").unwrap();
        let output = cli.wait_with_output().unwrap();
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(error.contains(&format!(
            ":{at}..{}: Unsupported(FieldTail)",
            at + member.len()
        )));
    }
}

#[test]
fn grouping_a_structure_formal_preserves_its_display_check() {
    let p = Prelude::standard().unwrap();
    for receiver in ["(x)", "((x))"] {
        for member in [".show", ".say"] {
            let header = format!("struct item {{n:int}}\npub f(x:item) = {receiver}{member}");
            for root in ["7", "f(item {n:1,})"] {
                let source = format!("{header}\n{root}");
                let err = p
                    .inspect_script(source.as_str().into())
                    .err()
                    .expect(&source);
                assert_eq!(
                    err.cause,
                    Cause::Unsupported(yu_syntax::SyntaxKind::FieldTail)
                );
                assert_eq!(err.range, header.len() - member.len()..header.len());
            }
        }
    }
    // These receivers are containers, not grouped formals.
    for receiver in ["[x]", "(x,)"] {
        let source = format!("struct item {{n:int}}\npub f(x:item) = {receiver}.show\n7");
        outputs(&source, &["7"], "");
    }
    outputs(
        "struct item {show:int}\npub f(x:item)=(x).show\nf(item {show:1,})",
        &["1"],
        "",
    );
}

#[test]
fn a_written_formal_only_checks_the_standard_say_fallback() {
    outputs(
        "struct item {say:int}\npub f(x:item)=x.say\nf(item {say:5,})",
        &["5"],
        "",
    );
    outputs(
        "struct item {n:int} with:\n    our s.say = s.n\npub f(x:item)=x.say\nf(item {n:4,})",
        &["4"],
        "",
    );
    // Do not preempt a separate show candidate based on the formal's nominal type.
    for declaration in [
        "struct item {show:int}",
        "struct item {n:int} with:\n    our s.show = s.n.show",
    ] {
        outputs(
            &format!("{declaration}\npub f(x:item)=x.say\n7"),
            &["7"],
            "",
        );
    }
    outputs("pub f(x:int)=x.say\nf 3", &["()"], "3\n");
}

#[test]
fn a_written_formal_preserves_other_display_and_reference_paths() {
    for (source, root) in [
        (
            "struct item {show:int}\npub f(x:item) = x.show\nf(item {show:1,})",
            "1",
        ),
        (
            "struct item {n:int} with:
    our s.show = s.n.show
pub f(x:item) = x.show
f(item {n:1,})",
            r#""1""#,
        ),
        ("pub f(x:{n:int}) = x.show\nf {n:1,}", r#""{n: 1}""#),
        (
            "pub f(x:(int, bool)) = x.show\nf((1,true))",
            r#""(1, true)""#,
        ),
        (
            "pub f(x:bool) = (if x: 1 else: true).show\n(f true, f false)",
            r#"("1", "true")"#,
        ),
        (
            "enum mark:\n    up\npub f(x:mark) = x.show\nf(mark::up)",
            r#""up""#,
        ),
        ("pub f(&x) = $x\n{my $n=7; f(&n)}", "7"),
    ] {
        outputs(source, &[root], "");
    }
    check("pub f x = x.show", &[("f", "'a -> str where 'a: Display")]);
}

#[test]
fn stored_display_waits_for_the_whole_module() {
    let decl = "my id x=x\nour p=id say";
    let err = Prelude::standard()
        .unwrap()
        .compile_script(decl.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::Ambiguous("Display".into()));
    let src = format!("{decl}\np 123");
    check(&src, &[("p", "int -> [out] ()")]);
    outputs(&src, &["()"], "123\n");
}

#[test]
fn a_shallow_resume_exposes_the_second_write_to_the_host() {
    for (body, row, main, stdout) in [
        ("k ()", "'a ['r[out]] -> ['r] 'a", "() -> [out] ()", "8\n"),
        (
            "{k ();k ()}",
            "'a ['r[out]] -> ['r] 'a",
            "() -> [out] ()",
            "8\n8\n",
        ),
        ("relay (k ())", "'a [out, 'r] -> ['r] 'a", "() -> ()", ""),
    ] {
        let src = format!(
            "our write ()=say 7
our relay (x:[out] _)=catch x: out::write s,k -> {body}
our main ()=relay {{write (); say 8}}
main ()"
        );
        check(
            &src,
            &[("write", "() -> [out] ()"), ("relay", row), ("main", main)],
        );
        outputs(&src, &["()"], stdout);
        let script = compile(&src);
        let schemes = script.schemes();
        let input = schemes[0]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0);
        let residual = schemes[1].1.activate(&[], &[input]).unwrap().steps;
        assert_eq!(
            residual,
            schemes[2].1.activate(&[], &[Row::new()]).unwrap().steps
        );
        assert_eq!(residual[0].is_empty(), stdout.is_empty());
    }
}

#[test]
fn a_failed_guard_restores_the_delimiter_and_a_write_in_an_arm_escapes() {
    let relay = r#"our relay (x:[out] _)=catch x:
    out::write s,k if s == "a" -> k ()"#;
    let src =
        format!("{relay}\nour main ()=relay {{print \"b\";print \"a\";print \"c\"}}\nmain ()");
    check(
        &src,
        &[
            ("relay", "'a ['r[out]] -> ['r] 'a"),
            ("main", "() -> [out] ()"),
        ],
    );
    outputs(&src, &["()"], "bc");
    let literal = src.replace("s,k if s == \"a\"", "\"a\",k");
    check(
        &literal,
        &[
            ("relay", "'a ['r[out]] -> ['r] 'a"),
            ("main", "() -> [out] ()"),
        ],
    );
    outputs(&literal, &["()"], "bc");
    let outer = format!(
        "{relay}
my listen (x:[out] _)=catch x:
    out::write s,k -> s
    _ -> \"\"
listen (relay (print \"b\"))"
    );
    outputs(&outer, &["\"b\""], "");
    outputs(
        r#"our echo (a:[out] _) = catch a: out::write s,k -> {print s; echo (k ())}
echo {print "a";print "b"}"#,
        &["()"],
        "ab",
    );
}

#[test]
fn protected_writes_only_reach_the_host_and_other_requests_still_need_handlers() {
    for (arg, main, result, stdout) in [
        ("f", "() -> [out] str", "\"\"", "4\n"),
        ("(f: _ -> [out] _)", "() -> str", "\"4\\n\"", ""),
    ] {
        let src = format!(
            "my listen {arg}=catch f():
    out::write s,k -> s
    _ -> \"\"
my log ()=say 4
our main ()=listen log
main ()"
        );
        check(&src, &[("main", main)]);
        outputs(&src, &[result], stdout);
    }
    let src = "act ping:
    our ask: () -> int
my lib (a:[out] _)=catch a: out::write s,k -> ()
lib {ping::ask();say 1}";
    let err = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap();
    assert!(matches!(err.cause, Cause::Unhandled(_)));
}

#[test]
fn a_terminal_write_can_cross_recursive_frames_and_resume_at_the_original_call() {
    for (guard, log) in [("", ""), (" if false", "0\n")] {
        let src = format!(
            "my h(x:[out] _)=catch x: out::write s,k{guard} -> k ()
our f(n:int):int=if n==0: ({{say 0; 0}}) else: h(f(n-1))+1
f 4"
        );
        check(&src, &[("f", "int -> [out] int")]);
        outputs(&src, &["4"], log);
    }
    let src = "my h(x:[out] _)=catch x: out::write s,k -> k () + k ()
our f(n:int):int=if n==0: 0 else: ({say n; f(n-1)+1})
h(f 4)";
    outputs(src, &["8"], "3\n2\n1\n3\n2\n1\n");
}

#[test]
fn debug_reopens_the_same_receiver_in_a_lambda_and_another_declaration() {
    let src = r#"our render x=x.debug
our call x=(\y -> y.debug) x
our fixed (x:int)=call x
our compare x=(x.eq x,render x)
our mixed x=(x.show,x.debug,x.show,x.debug)
our field(r:{debug:int})=r.debug
(fixed 17,call "a",compare true,field {debug:9,})"#;
    check(
        src,
        &[
            ("render", "'a -> str where 'a: Debug"),
            ("call", "'a -> str where 'a: Debug"),
            ("fixed", "int -> str"),
            ("compare", "'a -> (bool, str) where 'a: Eq, 'a: Debug"),
            (
                "mixed",
                "'a -> (str, str, str, str) where 'a: Display, 'a: Debug",
            ),
            ("field", "{debug: int} -> int"),
        ],
    );
    outputs(src, &[r#"("17", "\"a\"", (true, "true"), 9)"#], "");
}

#[test]
fn weak_debug_requires_one_resolved_dictionary() {
    let decl = "my id x=x\nmy render x=x.debug\nour p=id render";
    let err = Prelude::standard()
        .unwrap()
        .compile_script(decl.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::Ambiguous("Debug".into()));
    let src = format!("{decl}\np 33");
    check(&src, &[("p", "int -> str")]);
    outputs(&src, &["\"33\""], "");
}

#[test]
fn a_sibling_join_cannot_fix_a_weak_dictionary_in_either_order() {
    let prelude = Prelude::standard().unwrap();
    for (first, role) in [("show", "Display"), ("debug", "Debug")] {
        for second in ["debug", "show"] {
            let direct = format!("x.{first}");
            for (fallback, arg, element) in [
                ("1", "2", "int"),
                ("1", "true", "bool"),
                ("2.5", "1", "int"),
                ("1", r#""a""#, "str"),
            ] {
                let joined = format!("(if true: x[0] else: {fallback}).{second}");
                for (a, b) in [(&direct, &joined), (&joined, &direct)] {
                    let decl = format!(
                        "use std::list::*\nmy id x=x\nmy render (x:list _)=({a},{b})\nour p=id render"
                    );
                    if arg == "2" {
                        let err = prelude.compile_script(decl.clone().into()).err().unwrap();
                        assert_eq!(err.cause, Cause::Ambiguous(role.into()), "{decl}");
                    }
                    let src = format!("{decl}\np [{arg}]");
                    check(&src, &[("p", &format!("list {element} -> (str, str)"))]);
                    if arg == "true" {
                        let expected = if a == &direct {
                            r#"("[true]", "true")"#
                        } else {
                            r#"("true", "[true]")"#
                        };
                        outputs(&src, &[expected], "");
                    }
                }
            }
        }
    }
}

#[test]
fn later_specialization_cannot_replace_an_open_debug_demand_with_a_field() {
    let lib = Prelude::standard().unwrap();
    for arg in ["{debug:1,}", "(\\x -> x)"] {
        let src = format!("our render x=x.debug\nrender {arg}");
        assert!(lib.compile_script(src.into()).is_err(), "{arg}");
    }
    let src = "our render x=x.debug\nrender (just 1)\nrender [2]";
    outputs(src, &["\"opt::just 1\"", "\"[2]\""], "");
}
