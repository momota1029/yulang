//! §3b.3, §4.3, §5.2. A presence test can miss before the guard,
//! a default can suspend and the handler sees the selected packet.
use super::*;

#[test]
fn normal_return_preserves_nested_products() {
    let src = "our f x = catch ({child:{n:x,},}):
    {child:{n}} -> n
f 9";
    check(src, &[("f", "'a -> 'a")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["9"]);
}

#[test]
fn a_missing_field_skips_the_arm() {
    let src = "our f x = catch ({width:x,}):
    {other} -> other
    {width} -> width
f 4";
    check(src, &[("f", "'a -> 'a")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["4"]);
}

#[test]
fn defaults_see_the_prefix_of_a_normal_arm() {
    let src = "our recover r = catch r:
    {first, second=first} -> second
recover {first:10,}
recover {first:9,second:20}";
    check(src, &[("recover", "{first: 'a, second?: 'b} -> ('a | 'b)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["10", "20"]
    );
}

#[test]
fn different_action_results_preserve_presence() {
    let src = "our f b = catch (if b: ({n:3,}) else: ({})):
    {n} -> n
    _ -> 9
f true
f false";
    check(src, &[("f", "bool -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["3", "9"]);
}

#[test]
fn senders_share_a_signature_but_keep_presence_separate() {
    let src = "act q:
    our take: {opt?:int} -> int
our fire r = q::take r
our f b = catch (if b: fire {} else: fire {opt:1,}):
    q::take {opt}, k -> opt
    q::take _, k -> 0
f true
f false";
    check(
        src,
        &[("fire", "{opt?: int} -> [q] int"), ("f", "bool -> int")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["0", "1"]);
}

#[test]
fn missing_fields_do_not_match_padding() {
    let src = "act q:
    our take: {opt?: int} -> int
our f r = catch q::take r:
    q::take {opt:0}, k -> k 5
    q::take {opt=9}, k -> opt
f {}
f {opt:0,}
f {opt:1,}";
    check(src, &[("f", "{opt?: int} -> [q] int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["9", "5", "1"]
    );
}

#[test]
fn an_optional_pattern_keeps_the_unhandled_operation() {
    let src = "act q:
    our take: {opt?: int} -> int
our partial r = catch q::take r:
    q::take {opt}, k -> opt
catch (partial {}): q::take {opt=2}, k -> k opt
catch (partial {opt:4,}): q::take _, k -> 0";
    check(src, &[("partial", "{opt?: int} -> [q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["2", "4"]);
}

#[test]
fn a_missed_prefix_skips_defaults_and_a_resumed_default_returns_to_the_arm() {
    let src = "act q:
    our take: {flag: bool,opt?: int} -> int
act log:
    our emit: () -> int
our test r = catch q::take r:
    q::take {flag:true, opt=log::emit()}, k -> opt
    q::take _, k -> 99
catch (test {flag:false,}): log::emit(),k -> 0
catch (test {flag:true,}): log::emit(),k -> k 2 + k 3
catch (test {flag:true,opt:7}): log::emit(),k -> 0";
    check(src, &[("test", "{flag: bool, opt?: int} -> [log] int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["99", "5", "7"]
    );
}

#[test]
fn mixed_senders_evaluate_only_the_selected_default() {
    let src = "act q:
    our take: {opt?:int} -> int
act log:
    our emit: () -> int
our test b = catch (if b: q::take {opt:1,} else: q::take {}):
    q::take {opt=log::emit()}, k -> opt
catch test true: log::emit(),k -> k 42
catch test false: log::emit(),k -> k 42";
    check(src, &[("test", "bool -> [log] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1", "42"]);
}

#[test]
fn raw_resume_returns_the_original_record() {
    let src = "act q:
    our take: {opt?: int} -> int
our f x = catch ({my y = q::take x; {res:y,}}):
    {res} -> res
    q::take {opt=22}, k -> (k opt).res
f {}
f {opt:5,}";
    check(src, &[("f", "{opt?: int} -> [q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["22", "5"]);
}

#[test]
fn both_kinds_of_arms_can_return_records() {
    let src = "act q:
    our take: {opt?: int} -> int
our f x = catch ({my y = q::take x; {res:y,}}):
    {res} -> {value:res,}
    q::take {opt=22}, k -> {value:opt,}
(f {}).value
(f {opt:5,}).value";
    check(src, &[("f", "{opt?: int} -> {value: int}")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["22", "5"]);
}

#[test]
fn record_case_default_keeps_its_static_row_at_instantiation() {
    let src = "act ask:
    our get: () -> int
our f r = case r: {x = ask::get()} -> x
our g () = f {x:7,}
our h () = f {}
g ()
catch h (): ask::get(),k -> k 8";
    check(
        src,
        &[
            ("f", "{x?: 'a} -> [ask] ('a | int)"),
            ("g", "() -> [ask] int"),
            ("h", "() -> [ask] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["7", "8"]);
}

#[test]
fn caller_permissions_protect_optional_packets() {
    let src = r#"act q:
    our take: {opt?: int} -> int
my inner f = catch f():
    q::take {opt=23}, k -> opt
my outer(a:[q] _) = catch a:
    q::take {opt=42}, k -> k opt
outer (inner (\() -> q::take {}))
outer (inner (\() -> q::take {opt:4,}))"#;
    check(src, &[]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["42", "4"]);
}

#[test]
fn integer_and_bool_fields_cover_a_record_together() {
    let src = "our classify r = case r:
    {flag:true,n:(..0)} -> 0
    {flag:true,n:(1..)} -> 1
    {flag:false,n:_} -> 2
classify {n:0,flag:true}
classify {flag:true,n:4}
classify {n:0,flag:false}";
    check(src, &[("classify", "{flag: bool, n: int} -> int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["0", "1", "2"]
    );
}

#[test]
fn normal_tuple_arms_use_collective_coverage() {
    let src = "our classify x y = catch (x,y):
    (true,true) -> 0
    (true,false) -> 1
    (false,_) -> 2
classify true true
classify true false
classify false true";
    check(src, &[("classify", "bool -> bool -> int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["0", "1", "2"]
    );
}

#[test]
fn defaults_can_refer_to_a_required_payload_field() {
    let src = "act q:
    our take: {n:int,opt?:int} -> int
our read x = catch q::take x:
    q::take {n,opt=n}, k -> opt
read {n:4,}
read {opt:5,n:7}";
    check(src, &[("read", "{n: int, opt?: int} -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["4", "5"]);
}

#[test]
fn explicit_optional_type_allows_absence_in_case_and_catch() {
    for keyword in ["case", "catch"] {
        let src = format!(
            "our read_port(config: {{port?: int}}): int = {keyword} config:
    {{port: p}} -> p
    _ -> 80
read_port {{}}
read_port {{port:12,}}"
        );
        check(&src, &[("read_port", "{port?: int} -> int")]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["80", "12"]
        );
    }
}

#[test]
fn closed_matches_check_presence_at_the_source_type() {
    let prelude = Prelude::standard().unwrap();
    for form in ["case", "catch"] {
        for src in [
            format!("{form} ({{x:1,}}): {{x=2}} -> x"),
            format!("my r = {{x:1,}}\nmy answer = {form} r: {{x=2}} -> x\nanswer"),
            format!("our f (r:{{x:int}}) = {form} r: {{x=2}} -> x"),
        ] {
            let error = prelude
                .compile_script(src.as_str().into())
                .err()
                .unwrap_or_else(|| panic!("{src}"));
            assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
        }
        let src = format!(
            "my r:{{x?:int}} = {{x:1,}}
our pick a = {form} a: {{x=2}} -> x
{form} r: {{x=2}} -> x
pick {{x:1,}}
pick {{}}"
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["1", "1", "2"]
        );
    }
}

#[test]
fn reject_bad_patterns_and_sends_without_callers() {
    let prelude = Prelude::standard().unwrap();
    for (src, cause) in [
        (
            "our f (r:{flag?:bool}) = case r:
    {flag:true} -> 1
    {flag:false} -> 0",
            Cause::NonExhaustiveCase,
        ),
        (
            "our f r = case r:
    {flag:true} -> 1
    {flag:false} if true -> 0",
            Cause::NonExhaustiveCase,
        ),
        (
            "our f x = catch ({flag:x,}):
    {flag:true} -> 1
    {flag:false} if true -> 0",
            Cause::NonExhaustiveCase,
        ),
        (
            "our f (r:{x?: int}) = case r:
    {x} -> x",
            Cause::NonExhaustiveCase,
        ),
        ("our f (r:{x?: int}) = r.x", Cause::InconsistentTypes),
        (
            "act q:
    our take: {opt?: int} -> int
our bad () = q::take {opt:true,}",
            Cause::InconsistentTypes,
        ),
        (
            "act q:
    our take: {opt?: int} -> int
our send x = q::take x
our bad () = send {opt:true,}",
            Cause::InconsistentTypes,
        ),
        (
            "act q:
    our take: {opt: int} -> int
our foo x = catch q::take x: q::take {opt=3}, k -> opt",
            Cause::InconsistentTypes,
        ),
        (
            "our f (r:{x?: int}) = case r: {x: true} -> 1, _ -> 2",
            Cause::InconsistentTypes,
        ),
        (
            "act q:
    our take: {opt?: int} -> int
our foo x = catch q::take x:
    q::take {opt: true}, k -> 1
    q::take _, k -> 2",
            Cause::InconsistentTypes,
        ),
        (
            "act q:
    our take: {opt?: int} -> int
our foo x = catch q::take x: q::take r, k -> r.opt",
            Cause::InconsistentTypes,
        ),
        (
            "our classify r = case r:
    {flag:true,n:(..0)} -> 0
    {flag:true,n:(2..)} -> 1
    {flag:false,n:_} -> 2",
            Cause::NonExhaustiveCase,
        ),
    ] {
        let e = prelude
            .compile_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(e.cause, cause, "{src}");
    }
}

#[test]
fn an_effect_method_handles_optional_payloads() {
    let src = "act q:
    our take: {opt?: int} -> int
    our read(a:[q] _) = catch a:
        take {opt=33},k -> opt
our exec x = (q::take x).read
exec {}
exec {opt:1,}";
    check(src, &[("exec", "{opt?: int} -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["33", "1"]);
}

#[test]
fn record_spread_fills_a_dynamic_absence() {
    let src = "act q:
    our take: {opt?:int} -> int
our foo b = catch (if b: q::take {} else: q::take {opt:0,}):
    q::take {..r},k -> ({..r,opt:99}).opt
foo true
foo false";
    check(src, &[("foo", "bool -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["99", "0"]);
}

#[test]
fn nested_products_across_different_layouts() {
    let src = "our f b = catch (if b: ({n:{x:8,},}) else: ({})):
    {n:{x}} -> x
    _ -> 9
f true
f false";
    check(src, &[("f", "bool -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["8", "9"]);
}

#[test]
fn missing_parent_does_not_make_its_child_optional() {
    for form in ["case", "catch"] {
        for arms in ["{n} -> n.x\n    _ -> 2", "{n={x:2,}} -> n.x"] {
            let src = format!(
                "our f b = {form} (if b: ({{n:{{x:8,}},}}) else: ({{}})):\n    {arms}\nf true\nf false"
            );
            check(&src, &[("f", "bool -> int")]);
            assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["8", "2"]);
        }
    }
}

#[test]
fn two_literal_operation_arms_still_forward_absence() {
    let src = "act q:
    our take: {opt?: bool} -> int
our read b = catch (if b: q::take {} else: q::take {opt:false,}):
    q::take {opt:false}, k -> 1
    q::take {opt:true}, k -> 2
catch read true: q::take _, k -> 33
catch read false: q::take _, k -> 44";
    check(src, &[("read", "bool -> [q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["33", "1"]);
}

#[test]
fn reinstallation_preserves_the_next_layout() {
    let src = "act q:
    our take: {opt?: int} -> int
my work () =
    my a = q::take {}
    q::take {opt:a,}
my h(a:[q] _) = catch a:
    q::take {opt=5}, k -> h (k opt)
h (work ())";
    check(src, &[]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["5"]);
}

#[test]
fn independent_field_choices_share_coverage_subproblems() {
    let fields = |value: &str| {
        (0..64)
            .map(|i| format!("a{i}:{value}"))
            .collect::<Vec<_>>()
            .join(",")
    };
    let src = format!(
        "our f r = case r:\n    {{{}}} -> 1\nf {{{}}}",
        fields("(true | false)"),
        fields("true")
    );
    let script = compile(&src);
    assert_eq!(
        script.schemes()[0].1.to_string().split(": bool").count(),
        65
    );
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["1"]);
}

#[test]
fn dormant_member_reads_distinguish_scalars_from_dispatch_candidates() {
    let p = Prelude::standard().unwrap();
    for (definition, call, label, actual) in [
        ("pub bad() = 7.get()", "bad()", "get", "int"),
        ("pub bad(n: int) = n.get()", "bad(1)", "get", "int"),
        ("pub bad() = true.get()", "bad()", "get", "bool"),
        ("pub bad() = 7.len", "bad()", "len", "int"),
    ] {
        for root in ["7", call] {
            let src = format!("{definition}\n{root}");
            for err in [
                p.inspect_script(src.as_str().into()).err().expect(&src),
                p.compile_script(src.as_str().into()).err().expect(&src),
            ] {
                assert_eq!(err.cause, Cause::Unknown(label.into()), "{src}");
                assert_eq!(&src[err.range], format!(".{label}"));
                let shape = err.shape.expect(&src);
                assert_eq!(shape.actual, actual);
                assert_eq!(shape.required, format!("record {{{label}}}"));
            }
        }
    }
    check(
        "pub read(r) = r.get()\n7",
        &[("read", "{get: () -> ['e] 'a} -> ['e] 'a")],
    );
    for (source, expected) in [
        ("pub good() = 7.show\ngood()", r#""7""#),
        ("pub read() = { my $n = 42; (&n).get() }\nread()", "42"),
        (
            r"pub make() = {get: \() -> 42,}
pub read() = (make()).get()
read()",
            "42",
        ),
        (
            "act ask:
    our take: () -> int
    our get(x: [ask] _) = catch x:
        take(), k -> 42
        v -> v
pub read() = (ask::take()).get
read()",
            "42",
        ),
    ] {
        assert_eq!(
            compile(source).run(&mut Vec::new(), 200).unwrap(),
            [expected]
        );
    }
}

#[test]
fn a_written_structure_input_cannot_acquire_an_undeclared_field() {
    let p = Prelude::standard().unwrap();
    for prefix in ["", "struct other {missing:int}\n"] {
        for receiver in ["b", "((b))"] {
            let declaration =
                format!("{prefix}struct point {{x:int}}\npub pick(b:point)={receiver}.missing");
            for root in ["2", "pick(point {x:3, missing:4,})"] {
                let src = format!("{declaration}\n{root}");
                for err in [
                    p.inspect_script(src.as_str().into()).err().expect(&src),
                    p.compile_script(src.as_str().into()).err().expect(&src),
                ] {
                    assert_eq!(err.cause, Cause::Unknown("missing".into()), "{src}");
                    assert_eq!(&src[err.range], ".missing", "{src}");
                    let shape = err.shape.expect(&src);
                    assert_eq!(shape.actual, "point");
                    assert_eq!(shape.required, "record {missing}");
                }
            }
        }
    }
}

#[test]
fn written_structure_fields_are_checked_inside_the_defining_body() {
    let p = Prelude::standard().unwrap();
    for body in [
        "{b.missing}",
        "{my n=1; b.missing}",
        "{my same=b; same.missing}",
        "{my n=b.missing; n}",
        "if true: b.missing else: 0",
        "{((b)).missing}",
        "id(b.missing)",
    ] {
        let src = format!("struct point {{x:int}}\nour id t=t\npub pick(b:point)={body}\n2");
        for err in [
            p.inspect_script(src.as_str().into()).err().expect(&src),
            p.compile_script(src.as_str().into()).err().expect(&src),
        ] {
            assert_eq!(err.cause, Cause::Unknown("missing".into()), "{src}");
            assert_eq!(&src[err.range], ".missing", "{src}");
            let shape = err.shape.expect(&src);
            assert_eq!(shape.actual, "point");
            assert_eq!(shape.required, "record {missing}");
        }
    }
    for (body, expected) in [
        ("{my same=b; same.x}", "7"),
        ("if true: b.x else: 0", "7"),
        ("{my n=1; b.x+n}", "8"),
        ("{my b={missing:9,}; b.missing}", "9"),
    ] {
        let src = format!("struct point {{x:int}}\npub pick(b:point)={body}\npick(point {{x:7,}})");
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 200).unwrap(),
            [expected],
            "{src}"
        );
    }
}

#[test]
fn written_structure_fields_are_checked_in_projection_products() {
    let p = Prelude::standard().unwrap();
    for prefix in ["", "struct other {missing:int}\n"] {
        for body in [
            "b.(x,missing)",
            "b.{first:x,second:missing}",
            "b.(missing,)",
            "b.{missing}",
            "((b)).(x,missing)",
            "{my same=b; same.{first:x,second:missing}}",
            "b.(x,missing())",
        ] {
            let declaration = format!("{prefix}struct point {{x:int}}\npub pick(b:point)={body}");
            for root in ["say 2", "say: pick(point {x:3,})"] {
                let src = format!("{declaration}\n{root}");
                for err in [
                    p.inspect_script(src.as_str().into()).err().expect(&src),
                    p.compile_script(src.as_str().into()).err().expect(&src),
                ] {
                    assert_eq!(err.cause, Cause::Unknown("missing".into()), "{src}");
                    assert_eq!(&src[err.range], "missing", "{src}");
                    if root == "say 2" {
                        let shape = err.shape.expect(&src);
                        assert_eq!(shape.actual, "point");
                        assert_eq!(shape.required, "record {missing}");
                    }
                }
            }
        }
    }
}

#[test]
fn structural_projection_preserves_member_dispatch_and_lexical_receiver() {
    let prefix = r#"role Reader 'a:
    our a.read: () -> int
role Shadow 'a:
    our a.x: () -> int
struct point {x:int} with:
    impl Reader:
        our p.read () = p.x + 1
    impl Shadow:
        our p.x () = 7
    pub p.member () = p.x + 2
struct other {member:int}
"#;
    let source = format!(
        "{prefix}pub pick(b:point)=b.(x,read(),member())\npub named(b:point)=b.{{field:x,method:read()}}\n(pick(point {{x:2,}}), named(point {{x:2,}}))"
    );
    check(
        &source,
        &[
            ("pick", "point -> (int, int, int)"),
            ("named", "point -> {field: int, method: int}"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 200).unwrap(),
        ["((2, 3, 4), {field: 2, method: 3})"]
    );

    for (annotation, body, expected) in [
        ("point", "{my b={x:9,missing:7}; b.(x,missing)}", "(9, 7)"),
        ("point", "{my g q=q.(missing,); g {missing:7,}}", "(7,)"),
        ("{x:int}", "b.(x,x)", "(2, 2)"),
    ] {
        let argument = if annotation == "point" {
            "point {x:2,}"
        } else {
            "{x:2,}"
        };
        let src =
            format!("struct point {{x:int}}\npub pick(b:{annotation})={body}\npick({argument})");
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 200).unwrap(),
            [expected],
            "{src}"
        );
    }

    // Imported declaration identities and aliases must still select the
    // same fields and keep their own name-resolution scope.
    for (annotation, qualified, body, expected) in [
        ("m::point", "m::point", "b.(x,x)", "(2, 2)"),
        (
            "alias",
            "alias",
            "b.{first:x,second:x}",
            "{first: 2, second: 2}",
        ),
    ] {
        let prefix = "mod m:\n    pub struct point {x:int}\nuse m::point as alias\n";
        let src = format!("{prefix}pub pick(b:{annotation})={body}\npick({qualified} {{x:2,}})");
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 200).unwrap(),
            [expected],
            "{src}"
        );
        let invalid =
            src.replacen("x,x)", "x,missing)", 1)
                .replacen("second:x", "second:missing", 1);
        let err = Prelude::standard()
            .unwrap()
            .compile_script(invalid.as_str().into())
            .err()
            .expect(&invalid);
        assert_eq!(err.cause, Cause::Unknown("missing".into()), "{invalid}");
        assert_eq!(&invalid[err.range], "missing", "{invalid}");
    }
}

#[test]
fn linked_written_structure_inputs_cannot_acquire_missing_fields() {
    let p = Prelude::standard().unwrap();
    for (prefix, ty, constructor, owner) in [
        (
            "mod m:\n    pub struct point {x:int}\n",
            "m::point",
            "m::point",
            "m::point",
        ),
        (
            "mod m:\n    pub struct point {x:int}\nuse m::point as alias\n",
            "alias",
            "alias",
            "m::point",
        ),
        (
            "mod m:\n    pub struct point {x:int}\nuse m::point\n",
            "point",
            "point",
            "m::point",
        ),
        (
            "mod a:\n    pub struct point {x:int}\nmod b:\n    pub struct point {missing:int}\n",
            "a::point",
            "a::point",
            "a::point",
        ),
    ] {
        for (body, span) in [
            ("p.missing", ".missing"),
            ("p.(x,missing)", "missing"),
            ("p.{first:x,second:missing}", "missing"),
        ] {
            let declaration = format!("{prefix}pub pick(p:{ty})={body}");
            let call = format!("say: pick({constructor} {{x:2,}})");
            for root in ["say 42", call.as_str()] {
                let source = format!("{declaration}\n{root}");
                for err in [
                    p.inspect_script(source.as_str().into())
                        .err()
                        .expect(&source),
                    p.compile_script(source.as_str().into())
                        .err()
                        .expect(&source),
                ] {
                    assert_eq!(err.cause, Cause::Unknown("missing".into()), "{source}");
                    assert_eq!(&source[err.range], span, "{source}");
                    if root == "say 42" {
                        let shape = err.shape.expect(&source);
                        assert_eq!(shape.actual, owner);
                        assert_eq!(shape.required, "record {missing}");
                    }
                }
            }
        }
    }

    // The unqualified name inside its declaring module uses its own
    // declaration, not a flat name or a different module's spelling.
    for (body, span) in [("p.missing", ".missing"), ("p.(x,missing)", "missing")] {
        let source =
            format!("mod a:\n    pub struct point {{x:int}}\n    pub pick(p:point)={body}\nsay 42");
        for err in [
            p.inspect_script(source.as_str().into())
                .err()
                .expect(&source),
            p.compile_script(source.as_str().into())
                .err()
                .expect(&source),
        ] {
            assert_eq!(err.cause, Cause::Unknown("missing".into()), "{source}");
            assert_eq!(&source[err.range], span, "{source}");
        }
    }
}

#[test]
fn linked_structure_field_provenance_uses_the_lexical_declaration() {
    let source = r#"role Reader 'a:
    our a.read: () -> int
mod a:
    pub struct point {x:int} with:
        impl Reader:
            our p.read () = p.x + 1
        pub p.member () = p.x + 2
mod b:
    pub struct point {member:int}
use a::point as alias
pub qualified (p:a::point)=p.x
pub renamed (p:alias)=p.(x,read(),member())
pub other (p:b::point)=p.{field:member}
pub shadowed(p:alias)={my p={missing:9,}; p.(missing,)}
(qualified(a::point {x:2,}),renamed(alias {x:2,}),other(b::point {member:7,}),shadowed(alias {x:2,}))"#;
    assert_eq!(
        compile(source).run(&mut Vec::new(), 200).unwrap(),
        ["(2, (2, 3, 4), {field: 7}, (9,))"]
    );
    let prelude = Prelude::standard().unwrap();
    for ty in ["ghost::point", "m::ghost"] {
        let source =
            format!("mod m:\n    pub struct point {{x:int}}\npub f(p:{ty})=p.missing\nsay 42");
        for err in [
            prelude
                .inspect_script(source.as_str().into())
                .err()
                .expect(&source),
            prelude
                .compile_script(source.as_str().into())
                .err()
                .expect(&source),
        ] {
            assert_eq!(err.cause, Cause::Unknown("ghost".into()), "{source}");
            assert!(source[err.range].contains("ghost"), "{source}");
        }
    }

    // These forms use their existing annotation and selection paths.
    // No applied generic, transparent alias or anonymous record acquires
    // a new written nominal provenance merely from a similar spelling.
    for (source, expected) in [
        (
            "struct point {x:int}\ntype alias=point\npub f(p:alias)=p.x\nf(point {x:2,})",
            "2",
        ),
        (
            "mod m:\n    pub struct point {x:int}\npub type alias={missing:int}\npub f(p:alias)=p.missing\nf({missing:7,})",
            "7",
        ),
        (
            "mod m:\n    pub struct point 'a {x:'a}\nuse m::point as alias\npub f(p:alias int)=p.x\nf(alias {x:2,})",
            "2",
        ),
        (
            "mod a:\n    pub struct point {x:int}\nmod b:\n    pub type point=int\npub f(p:b::point)=p\nf 7",
            "7",
        ),
        ("pub f p=p.missing\nf {missing:7,}", "7"),
        (
            "pub f(p:std::prelude::ref _ str)=p.get()\n{ my $r = \"kept\"; f (&r) }",
            r#""kept""#,
        ),
    ] {
        assert_eq!(
            compile(source).run(&mut Vec::new(), 200).unwrap(),
            [expected],
            "{source}"
        );
    }
}
