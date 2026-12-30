//! §4.2. Declared value types survive generalization and reopening.
//! T3 checks the body without fixing the effect row.
use super::*;

#[test]
fn a_final_binding_checks_its_initializer_and_returns_unit() {
    for (body, ty, stdout) in [
        ("my y=x", "any -> ()", ""),
        ("my y:int=x", "int -> ()", ""),
        ("x; my y=1", "any -> ()", ""),
        ("my y=say 1", "any -> [out] ()", "1\n"),
    ] {
        let src = format!("our end x={{{body}}}\nend 3");
        check(&src, &[("end", ty)]);
        let mut out = Vec::new();
        assert_eq!(compile(&src).run(&mut out, 128).unwrap(), ["()"]);
        assert_eq!(out, stdout.as_bytes());
    }
}

#[test]
fn both_sides_of_an_arrow_expose_the_converted_value() {
    let src = "our constant x: float = 1
our identity (x:float) = x
our widen (x:int):float = x
our a () = constant true
our b () = identity 2
our c () = widen 3
a()
b()
c()";
    check(
        src,
        &[
            ("constant", "any -> float"),
            ("identity", "float -> float"),
            ("widen", "int -> float"),
            ("a", "() -> float"),
            ("b", "() -> float"),
            ("c", "() -> float"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["1.0", "2.0", "3.0"]
    );
}

#[test]
fn a_record_result_checks_its_fields_and_hides_the_extra_width() {
    let src = "our wrap x: {x:float} = {x:x,y:2}
our out () = (wrap 1).x
out()";
    check(
        src,
        &[("wrap", "float -> {x: float}"), ("out", "() -> float")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1.0"]);
}

#[test]
fn result_rows_keep_a_direct_named_record_annotation() {
    let direct = r#"pub direct(): [out] {x:int} = {say "plain"; {x:7,extra:99}}
pub pick(b:bool): [out] {x?:int,y:int} =
    {say "seen"; if b: ({x:42,y:3,hidden:8}) else: ({y:4,hidden:9})}
my {x:a=2,y:m}=pick true
my {x:b=2,y:n}=pick false
(direct(),a,m,b,n)"#;
    let grouped = direct
        .replace("[out] {x:int}", "[out] ({x:int})")
        .replace("[out] {x?:int,y:int}", "[out] ({x?:int,y:int})");
    for source in [direct, &grouped] {
        check(
            source,
            &[
                ("direct", "() -> [out] {x: int}"),
                ("pick", "bool -> [out] {x?: int, y: int}"),
            ],
        );
        let mut out = Vec::new();
        assert_eq!(
            compile(source).run(&mut out, 128).unwrap(),
            ["({x: 7}, 42, 3, 2, 4)"],
        );
        assert_eq!(out, b"seen\nseen\nplain\n");
    }

    let prelude = Prelude::standard().unwrap();
    for (row, body, usage, rejected) in [
        ("[]", r#"{say "seen"; {x:42,}}"#, "", "[]"),
        (
            "[out]",
            r#"{say "seen"; {x:true,}}"#,
            "",
            r#"{say "seen"; {x:true,}}"#,
        ),
        (
            "[out]",
            r#"{say "seen"; {x:42,extra:9}}"#,
            "\n(bad()).extra",
            "(bad()).extra",
        ),
    ] {
        let bare = format!("pub bad(): {row} {{x:int}} = {body}{usage}");
        let grouped = bare.replace(" {x:int} =", " ({x:int}) =");
        for source in [bare, grouped] {
            let error = prelude.compile_script(source.clone().into()).err().unwrap();
            assert_eq!(error.cause, Cause::InconsistentTypes, "{source}");
            assert_eq!(source[error.range].trim(), rejected, "{source}");
        }
    }
}

#[test]
fn structural_projections_reuse_the_receiver_and_normal_member_types() {
    let source = r#"pub tuple(r: {x:int, y:int}) = r.(x, y)
pub record(r: {x:int, y:int}) = r.{first:x, second:y}
pub singleton(r: {x:int}) = r.(x,)
pub shorthand(r: {x:int}) = r.{x}
my p = {x:2,y:3}
(tuple p, (p.(x, y)).0, (record p).second, singleton p, shorthand p)"#;
    check(
        source,
        &[
            ("tuple", "{x: int, y: int} -> (int, int)"),
            ("record", "{x: int, y: int} -> {first: int, second: int}"),
            ("singleton", "{x: int} -> (int,)"),
            ("shorthand", "{x: int} -> {x: int}"),
        ],
    );
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        ["((2, 3), 2, 3, (2,), {x: 2})"]
    );

    let prelude = Prelude::standard().unwrap();
    let expanded = prelude
        .compile_script(
            "my p = {x:2,}
(p.missing, p.x)"
                .into(),
        )
        .err()
        .unwrap();
    let projected = prelude
        .compile_script(
            "my p = {x:2,}
p.(missing,x)"
                .into(),
        )
        .err()
        .unwrap();
    assert_eq!(projected.cause, expanded.cause);

    // A resolved selector keeps its own identifier span. Ordinary dot
    // access also includes its punctuation, but names the same member.
    let expanded_source = "1.missing";
    let projected_source = "1.(missing,)";
    let expanded = prelude
        .compile_script(expanded_source.into())
        .err()
        .unwrap();
    let projected = prelude
        .compile_script(projected_source.into())
        .err()
        .unwrap();
    assert_eq!(projected.cause, expanded.cause);
    assert_eq!(&expanded_source[expanded.range], ".missing");
    assert_eq!(&projected_source[projected.range], "missing");
}

#[test]
fn structural_projection_reuses_reference_and_function_field_calls() {
    let source = r#"pub read() = {my $cell = "kept"; my r = &cell; r.(get(), get())}
pub apply_record() = {my r = {call:(\n -> n+1),item:7}; r.(item, call(5))}
(read(), apply_record())"#;
    check(
        source,
        &[
            ("read", "() -> (str, str)"),
            ("apply_record", "() -> (int, int)"),
        ],
    );
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        [r#"(("kept", "kept"), (7, 6))"#]
    );
}

#[test]
fn structural_projection_does_not_add_spread_or_assignment_forms() {
    use yu_syntax::SyntaxKind;
    let prelude = Prelude::standard().unwrap();
    for (source, kind) in [
        (
            "my p = {x:1,y:{a:2,}}
p.{first:x,..y}",
            SyntaxKind::ProjectionRecordTail,
        ),
        (
            "my $p = {x:1,y:2}
&p.(x,y) = (8,9)
$p.x",
            SyntaxKind::OperatorChain,
        ),
        (
            "my $p = {x:1,y:2}
&p.{x,y} = {x:8,y:9}
$p.x",
            SyntaxKind::OperatorChain,
        ),
    ] {
        let diagnostic = prelude.compile_script(source.into()).err().unwrap();
        assert_eq!(diagnostic.cause, Cause::Unsupported(kind), "{source}");
    }
}

#[test]
fn structural_projection_evaluates_members_in_order_even_when_discarded() {
    let source = r#"struct point {x:int,y:int} with:
    our p.add n = {say "method"; p.y+n}
    our p.hidden n = {say "method"; "hidden"}
my take() = {say "receiver"; point {x:2,y:3}}
pub picked() = take().(x, add({say "argument";4}))
pub renamed() = take().{first:x, first:hidden({say "argument";4})}
pub empty() = take().()
pub empty_record() = take().{}
(picked(), renamed(), empty(), empty_record())"#;
    check(
        source,
        &[
            ("picked", "() -> [out] (int, int)"),
            ("renamed", "() -> [out] {first: int}"),
            ("empty", "() -> [out] ()"),
            ("empty_record", "() -> [out] {}"),
        ],
    );
    let mut out = Vec::new();
    assert_eq!(
        compile(source).run(&mut out, 128).unwrap(),
        ["((2, 7), {first: 2}, (), {})"]
    );
    assert_eq!(
        out,
        b"receiver\nargument\nmethod\nreceiver\nargument\nmethod\nreceiver\nreceiver\n"
    );
}

#[test]
fn computation_and_callback_rows_survive_a_scalar_cast() {
    let src = "act ask:
    our get: () -> int
our lift (a: [ask] int): [ask] float = a
our via () = lift (ask::get())
our call (g: int -> [ask] float) = g 1
our get x = ask::get()
our invoked () = call get
our pure () = call (\\x -> x)
catch via(): ask::get(), k -> k 1
catch invoked(): ask::get(), k -> k 2
pure()";
    check(
        src,
        &[
            ("lift", "int ['r[ask]] -> ['r] float"),
            ("via", "() -> [ask] float"),
            ("call", "(int -> ['e[ask]] float) -> ['e] float"),
            ("get", "any -> [ask] int"),
            ("invoked", "() -> [ask] float"),
            ("pure", "() -> float"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["1.0", "2.0", "1.0"]
    );
}

#[test]
fn the_check_survives_removing_the_alias_from_the_result() {
    let prelude = Prelude::standard().unwrap();
    for src in [
        "our bad (x:float): int = x",
        "our bad (x:float) = if x: 1 else: 0",
        "our widen x:float = x\nour bad () = widen true",
        "our widen x:float = 1\nour narrow (n:int) = n\nour bad () = narrow (widen true)",
        "our widen x:{x:float} = {x:x,}\nour bad () = widen true",
    ] {
        let e = prelude.compile_script(src.into()).err().expect(src);
        assert_eq!(e.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn an_expression_annotation_constrains_the_whole_value_and_preserves_its_row() {
    let src = "type flag=bool
act ask:
    our get: () -> int
our read () = (ask::get() as float)
our widen x = (x as float)
if (true as flag): widen 42 else: 0.0
(1 + 2 as float)
([] as list int)
catch read(): ask::get(), k -> k 8";
    check(
        src,
        &[("read", "() -> [ask] float"), ("widen", "float -> float")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["42.0", "3.0", "[]", "8.0"]
    );
    let prelude = Prelude::standard().unwrap();
    for bad in [
        "our bad x y = (true as int)",
        "our bad x y = {(true as int); 0}",
    ] {
        let err = prelude.compile_script(bad.into()).err().expect(bad);
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn interpolation_checks_every_field_before_specialization() {
    let src = r#"act ask:
    our get: () -> int
our show_value x = "value=%{x}"
our hex n = "%x{n}=%X{ask::get()}"
catch hex 15: ask::get(), k -> k 14"#;
    check(
        src,
        &[
            ("show_value", "'a -> str where 'a: Display"),
            ("hex", "int -> [ask] str"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["\"f=E\""]);
    let bad = r#"my unused x y = "%x{false}""#;
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn tuple_holes_retain_their_sources_and_fixed_fields_convert_at_the_boundary() {
    let src = r#"our pair x: [] (_, (float, str)) = (x,(1,"x"))
our identity (x: (_, float)) = x
our one x: (float,) = (x,)
our scalar x: (float) = x
our use_pair () = pair true
use_pair()
identity ("a", 2)
one 3
scalar 4"#;
    check(
        src,
        &[
            ("pair", "'a -> ('a, (float, str))"),
            ("identity", "('a, float) -> ('a, float)"),
            ("one", "float -> (float,)"),
            ("scalar", "float -> float"),
            ("use_pair", "() -> (bool, (float, str))"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#"(true, (1.0, "x"))"#, r#"("a", 2.0)"#, "(3.0,)", "4.0"]
    );
}

#[test]
fn deferred_tuple_inputs_convert_only_on_force() {
    let src = "our force (x:[_] (_,float)) = x
our skip (x:[_] (_,float)) = 0
skip {say 7; (true,1)}
force {say 8; (true,1)}";
    check(
        src,
        &[
            ("force", "('a, float) ['r[_]] -> ['r] ('a, float)"),
            ("skip", "(any, float) ['r[_]] -> int"),
        ],
    );
    let mut output = Vec::new();
    assert_eq!(
        compile(src).run(&mut output, 128).unwrap(),
        ["0", "(true, 1.0)"]
    );
    assert_eq!(output, b"8\n");
}

#[test]
fn tuple_annotations_reject_unused_mismatches() {
    let lib = Prelude::standard().unwrap();
    for body in ["(x,3)", r#"(x,"a","b")"#, "1"] {
        let src = format!("our f x: (_,str) = {body}");
        assert_eq!(
            lib.compile_script(src.into()).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn a_reinstalled_handler_keeps_the_tuple_hole_and_the_inferred_row() {
    let src = r#"act out:
    our emit: str -> ()
our listen(x: [_] _, log: str): (_, str) = catch x:
    out::emit o, k -> listen(k (), log + o)
    v -> (v, log)
listen {out::emit "a"; out::emit "b"; 9} """#;
    check(src, &[("listen", "'a ['r[_]] -> str -> ['r] ('a, str)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#"(9, "ab")"#]
    );
}

#[test]
fn nominal_parameters_share_header_variables_and_reopen_per_call() {
    let src = "struct pair 'a 'b {snd:'b, fst:'a}
struct box 'a {v:'a}
our inspect (x:pair 'a 'b)=(x.fst,x.snd)
our both(x:box 'a,y:box 'a)=(x.v,y.v)
our loose(x:box _,y:box _)=(x.v,y.v)
our joined ()=both (box {v:1}) (box {v:true})
inspect (pair {snd:true,fst:8})
joined ()
both (box {v:2}) (box {v:3})";
    check(
        src,
        &[
            ("inspect", "pair('a, 'b) -> ('a, 'b)"),
            ("both", "box 'a -> box 'a -> ('a, 'a)"),
            ("loose", "box 'a -> box 'b -> ('a, 'b)"),
            ("joined", "() -> (int | bool, int | bool)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(8, true)", "(1, true)", "(2, 3)"]
    );
    let bad = "struct box 'a {v:'a}
struct alt 'a {v:'a}
our read (x:box 'a)=x.v
our bad ()=read (alt {v:1})";
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn derived_equality_passes_field_requirements_to_each_instantiation() {
    for (role, comparison) in [("Eq", "x.eq y"), ("std::core::cmp::Eq", "x == y")] {
        let src = format!(
            r#"struct pair 'a {{x:'a,y:'a}} derives {role}
pub same(x:pair 'a,y:pair 'a)={comparison}
same (pair {{x:1,y:2}}) (pair {{x:2,y:2}})
same (pair {{x:true,y:false}}) (pair {{x:true,y:false}})
same (pair {{x:"a",y:"b"}}) (pair {{x:"a",y:"c"}})"#
        );
        check(&src, &[("same", "pair 'a -> pair 'a -> bool where 'a: Eq")]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["false", "true", "false"]
        );
    }
    assert!(
        matches!(Prelude::standard().unwrap().compile_script("struct point 'a {x:'a} derives Eq, Eq".into()).err().unwrap().cause, Cause::Ambiguous(name) if name=="Eq")
    );
}

#[test]
fn equality_via_only_requires_and_compares_the_selected_field() {
    for declaration in [
        "struct pair 'a 'b {note:'a,key:'b} derives Eq via key",
        "struct pair 'a 'b derives Eq via key:\n    note:'a\n    key:'b",
        "struct pair 'a 'b {note:'a,key:'b} with:\n    derives Eq via key",
        "struct pair 'a 'b {note:'a,key:'b} with { derives Eq via key }",
        "struct pair 'a 'b {note:'a,key:'b} with: derives Eq via key",
    ] {
        let src = format!(
            "{declaration}
pub same(x:pair 'a 'b,y:pair 'a 'b)=(x.note,x.eq y)
same (pair {{note:1,key:true}}) (pair {{note:2,key:true}})
same (pair {{note:1,key:true}}) (pair {{note:1,key:false}})"
        );
        check(
            &src,
            &[(
                "same",
                "pair('a, 'b) -> pair('a, 'b) -> ('a, bool) where 'b: Eq",
            )],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["(1, true)", "(1, false)"]
        );
    }
}

#[test]
fn equality_via_resolves_names_even_without_a_scalar_layout() {
    let open = r#"struct keyed 'a {key:'a,items:list str} derives Eq via key
pub same(x:keyed 'a,y:keyed 'a)=x.eq y
same (keyed {key:1,items:["a"]}) (keyed {key:1,items:["b"]})"#;
    check(
        open,
        &[("same", "keyed 'a -> keyed 'a -> bool where 'a: Eq")],
    );
    assert_eq!(compile(open).run(&mut Vec::new(), 128).unwrap(), ["true"]);
    let src = r#"struct point {key:int,other:list str} derives Eq via key
(point {key:2,other:["a"]}).eq (point {key:2,other:["b"]})"#;
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["true"]);
    let lib = Prelude::standard().unwrap();
    for src in [
        "struct point {value:int} derives Eq via missing",
        "struct point {value:list str} with:\n    derives Eq via missing",
    ] {
        let err = lib.compile_script(src.into()).err().unwrap();
        assert_eq!(&src[err.range], "missing");
        assert_eq!(
            err.cause,
            Cause::UnknownDeriveField {
                owner: "point".into(),
                field: "missing".into()
            }
        );
    }
}

#[test]
fn named_computation_result_is_checked_before_each_instance_opens() {
    let src = r#"act console:
    pub read: () -> int
our run(action: [console] 'a): 'a = catch action:
    console::read(), k -> k 42
(run (console::read()), run "hello")"#;
    for annotation in ["'a", "[console] 'a"] {
        let src = src.replace("): 'a =", &format!("): {annotation} ="));
        check(&src, &[("run", "'a ['r[console]] -> ['r] 'a")]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            [r#"(42, "hello")"#]
        );
    }
    let decl = src.split("\n(run").next().unwrap();
    for bad in [
        decl.replace("k 42", "42"),
        decl.replace("): 'a =", "): 'other ="),
        "our wrong (x: [_] 'a) (y: [_] 'b): 'a = y".into(),
    ] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(bad.clone().into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes, "{bad}");
    }
}

#[test]
fn repeated_value_names_do_not_share_computation_rows() {
    let src = r#"act first:
    pub read: () -> int
act second:
    pub read: () -> int
our pick (x: [first] 'a) (y: [second] 'a): 'a = catch y:
    second::read(), k -> k 7
our strict (x: [_] 'a) (y: 'a): 'a = x
(pick 5 (second::read()), pick "y" "x", strict true false)"#;
    check(
        src,
        &[
            ("pick", "'a ['r[first]] -> 'a ['r1[second]] -> ['r1] 'a"),
            ("strict", "'a ['r[_]] -> 'a -> ['r] 'a"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#"(7, "x", true)"#]
    );
}

#[test]
fn a_declared_operation_return_row_is_additive_and_latent() {
    let src = r#"type answer = int
type noarg = unit
act query:
    our get: ((noarg)) -> [query, spare, spare] ((answer))
act spare:
    our note: () -> int
    our unused: () -> int
pub direct() = query::get()
pub saved = query::get
pub called() = saved()
pub deferred(): [] int = {my value = query::get; 7}
pub caught() = catch query::get():
    query::get(), _ -> 42
pub residual() = catch caught():
    spare::note(), _ -> 93
pub cleared() = catch caught():
    spare::note(), _ -> 93
    spare::unused(), _ -> 94
(deferred(), caught(), residual(), cleared())
catch (catch called():
    query::get(), k -> {say 5; k 5}
):
    spare::note(), _ -> {say 93; 93}
    spare::unused(), _ -> {say 94; 94}"#;
    check(
        src,
        &[
            ("direct", "() -> [query, spare] int"),
            ("saved", "() -> [query, spare] int"),
            ("called", "() -> [query, spare] int"),
            ("deferred", "() -> int"),
            ("caught", "() -> [spare] int"),
            ("residual", "() -> [spare] int"),
            ("cleared", "() -> int"),
        ],
    );
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 128).unwrap(),
        ["(7, 42, 42, 42)", "5"]
    );
    assert_eq!(out, b"5\n");
}

#[test]
fn an_empty_return_row_cannot_remove_the_declaring_operation() {
    for (row, residual) in [("[]", "() -> int"), ("[query, query]", "() -> [query] int")] {
        let src = format!(
            "act query:
    our get: () -> {row} int
    our other: () -> int
pub direct() = query::get()
pub caught() = catch query::get():
    query::get(), _ -> 42
caught()"
        );
        check(
            &src,
            &[("direct", "() -> [query] int"), ("caught", residual)],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["42"]);
    }
}

#[test]
fn payload_effect_and_return_annotation_both_reach_the_caller() {
    let src = r#"act input:
    our get: () -> int
act spare:
    our note: () -> int
act target:
    our echo: int -> [spare] int
pub total() = target::echo(input::get())
catch (catch total():
    input::get(), k -> k 17
):
    target::echo item, k -> k (item + 1)"#;
    check(src, &[("total", "() -> [input, spare, target] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["18"]);
}

#[test]
fn operation_return_rows_do_not_widen_callback_permissions() {
    let src = r#"act spare:
    our note: () -> int
act query:
    our get: () -> [spare] int
my visible (f: () -> [query] int) = catch f():
    query::get(), _ -> 41
    spare::note(), _ -> 99
pub via() = visible query::get
via()"#;
    check(src, &[("via", "() -> [spare] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["41"]);
    let bad = src.replace("pub via() =", "pub via(): [] int =");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn operation_return_row_names_resolve_in_the_declaring_module() {
    let origin = r#"mod origin:
    pub act query:
        our get: () -> [spare] int
    pub act spare:
        our note: () -> int
    pub open() = catch query::get():
        query::get(), _ -> 42
    pub clear() = catch open():
        spare::note(), _ -> 99
"#;
    let src = format!("{origin}origin::clear()");
    check(
        &src,
        &[
            ("origin::open", "() -> [spare] int"),
            ("origin::clear", "() -> int"),
        ],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["42"]);
    let bad = format!(
        "{origin}mod shadow:
    pub act spare:
        our note: () -> int
    pub wrong(): [spare] int = origin::open()"
    );
    let err = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn unresolved_operation_return_rows_are_rejected_at_the_declaration() {
    let lib = Prelude::standard().unwrap();
    let source = "act query:\n    our get: () -> [unknown] int";
    let err = lib.compile_script(source.into()).err().unwrap();
    assert_eq!(err.cause, Cause::Unknown("unknown".into()));
    assert_eq!(&source[err.range], "unknown");
    for source in [
        "act query:\n    our get: () -> [_] int",
        "act query:\n    our get: () -> ['r] int",
        "act query 'a:\n    our get: () -> [] 'a",
        "act query:\n    our get: () -> [] (int, int)",
        "act query:\n    our get: () -> [std::io::console::out] int",
        "mod std:
    mod control:
        mod nondet:
            pub ordinary() = 42
act query:
    our get: () -> [std::control::nondet::nondet] int",
    ] {
        assert!(lib.compile_script(source.into()).is_err(), "{source}");
    }
}

#[test]
fn explicit_any_accepts_every_shape_and_hides_its_source() {
    let src = r#"our pass(x:any) = x
our ignore(x:any) = 3
our hide():any = (1,true)
our use_it() = pass "hello"
pass true
pass (1,2)
ignore {x:3,}
ignore (\x -> x)
hide()
use_it()"#;
    check(
        src,
        &[
            ("pass", "any -> any"),
            ("ignore", "any -> int"),
            ("hide", "() -> any"),
            ("use_it", "() -> any"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "(1, 2)", "3", "3", "(1, true)", r#""hello""#]
    );
}

#[test]
fn explicit_any_cannot_be_narrowed_in_unused_bodies_or_after_reopening() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "our wrong(x:any):int=x",
        "our wrong(x:any)=if x: 1 else: 0",
        "our wrong(x:any)=x 1",
        "our wrong(x:any)=x.foo",
        "our wrong(x:any)=x.0",
        "our wrong(x:any)=x[0]",
        "our wrong(x:any)=x+x",
        "our wrong(x:any)=x==x",
        "our wrong(x:any)=x<x",
        "our wrong(x:any)=say x",
        "our wrong(x:{v:any}):bool=x.v",
        "our wrong(x:[_] any):int=x",
        "our hidden():any=1\nour wrong()=hidden() 3",
        "our wrap(x:any)=[x]\nmy bad:list int=wrap 1",
        "our wrap(x:list any)=x\nmy xs:list int=[1]\nwrap xs",
        "our wrong():int=1 as any",
        "our pass(x:any)=x\nour wrong():int=pass 1",
        "our hide():any=true\nmy n:bool=hide()",
        "my n:any=3\nmy m:int=n",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn explicit_any_survives_joins_fields_and_list_reads() {
    let src = r#"our branch(b:bool,x:any)=if b: x else: (1,true)
our read(r:{v:any})=r.v
our head(xs:list any)=xs[0]
our opaque()=1 as any
branch false 3
read {v:"text",}
head [1,2]
opaque()"#;
    check(
        src,
        &[
            ("branch", "bool -> any -> any"),
            ("read", "{v: any} -> any"),
            ("head", "list any -> any"),
            ("opaque", "() -> any"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(1, true)", r#""text""#, "1", "1"]
    );
}

#[test]
fn inferred_any_from_a_read_or_spread_absorbs_a_structural_sibling() {
    let src = "our mix(xs:list any)=[xs[0],(1,true)]
our spread(xs:list any)=[(2,false),..xs]
our choose(xs:list any,b:bool)=if b: xs[0] else: (3,true)
mix [1,2]
spread [1,2]
choose [1,2] false
choose [1,2] true";
    check(
        src,
        &[
            ("mix", "list any -> array any"),
            ("spread", "list any -> array any"),
            ("choose", "list any -> bool -> any"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[1, (1, true)]", "[(2, false), 1, 2]", "(3, true)", "1"]
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "my a:list any=[1,2]\nmy xs=[a[0],(1,true)]\nxs[0]+1",
        "my a:list any=[1,2]\nmy b:list (int,bool)=[a[0],(1,true)]",
        "my a:list any=[1,2]\nmy b:list int=[3]\n[a[0],(1,true)]+b",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn list_branches_share_the_any_center_before_literal_items_are_aligned() {
    let src = "our pick(b:bool,xs:list any)=if b: [xs[0],(1,true)] else: xs
our fresh(b:bool,xs:list any)=if b: [(1,true)] else: [xs[0]]
our view(xs:list any)=case xs: [x,..tail] -> [(x,true)], [] -> xs
pick true [1,2]
pick false [1,2]
fresh true [1]
fresh false [2]
view [1,2]
view []";
    check(
        src,
        &[
            ("pick", "bool -> list any -> list any"),
            ("fresh", "bool -> list any -> array any"),
            ("view", "list any -> list any"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [
            "[1, (1, true)]",
            "[1, 2]",
            "[(1, true)]",
            "[2]",
            "[(1, true)]",
            "[]"
        ]
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "my src:list any=[1,2]\nmy ints:list int=[1]\nif true: ints else: src",
        "my src:list any=[1,2]\nmy pairs:list (int,bool)=[(1,true)]\nif true: src else: pairs",
        "my src:list any=[1,2]\nmy z=if true: [(1,true)] else: src\nz[0].0",
        "my src:list any=[1,2]\nmy z=if true: [(1,true)] else: [src[0]]\nz[0]+1",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn a_known_list_read_supplies_any_before_structural_index_selection() {
    let src = r#"our pick(b:bool,xs:list any)=if b: [xs[0],(1,true)] else: [3]
our dual(xs:list any)={my t={index:(\i -> i+1),}; [xs[0],(t[2],true)]}
pick true [1,2]
pick false []
dual ["x"]"#;
    check(
        src,
        &[
            ("pick", "bool -> list any -> array any"),
            ("dual", "list any -> array any"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[1, (1, true)]", "[3]", r#"["x", (3, true)]"#]
    );
}

#[test]
fn inferred_any_in_a_product_does_not_widen_sibling_fields() {
    let src = "our pairs(xs:list any)=[(xs[0],1),((1,true),2)]
my ys=pairs [3]
ys
ys[0].1+ys[1].1
ys[1].0";
    check(src, &[("pairs", "list any -> array (any, int)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[(3, 1), ((1, true), 2)]", "3", "(1, true)"]
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "my x:any=1\nmy a=[(x,2),((1,true),1)]\na[0].0.0",
        "my x:any=1\nmy a=[(x,2),((1,true),false)]\na[0].1+1",
        "my x:any=1\nmy a:list ((int,bool),int)=[(x,2),((1,true),1)]",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn inferred_any_record_field_survives_reopening_the_function_result() {
    let src = "our rows(x:any)=[{v:x,w:1,},{v:(1,true),w:2,}]
my ys=rows 3
ys[0].w+ys[1].w
ys[1].v";
    check(src, &[("rows", "any -> array {v: any, w: int}")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["3", "(1, true)"]
    );
    let bad = format!("{src}\nys[0].v+1");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn explicit_any_accepts_structural_elements_at_list_construction() {
    let src = r#"our id(x:list any)=x
our head(x:list any)=x[0]
our get(x:array any)=x[0]
our hidden():list any=[(9,10)]
id [(1,2),(3,4)]
head [{v:1,}]
head [just 1,nil]
get [[2,3]]
hidden()
head [{say "once"; (5,6)}]"#;
    check(
        src,
        &[
            ("id", "list any -> list any"),
            ("head", "list any -> any"),
            ("get", "array any -> any"),
            ("hidden", "() -> list any"),
        ],
    );
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 128).unwrap(),
        [
            "[(1, 2), (3, 4)]",
            "{v: 1}",
            "opt::just 1",
            "[2, 3]",
            "[(9, 10)]",
            "(5, 6)"
        ]
    );
    assert_eq!(out, b"once\n");
}

#[test]
fn explicit_any_can_fix_a_weak_list_through_aliases_and_nested_uses() {
    let src = "our id(x:list any)=x
my one=[(1,2)]
my other=one
my ys:list any=other
my nested=[[(3,4)]]
my rows:list (list any)=nested
my pairs:list (any,int)=[((5,6),7)]
my records:list {v:any}=[{v:(8,9),}]
id one
ys
rows[0][0]
pairs[0].1
records[0].v";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[(1, 2)]", "[(1, 2)]", "(3, 4)", "7", "(8, 9)"]
    );
}

#[test]
fn explicit_any_keeps_invariant_list_centers_and_other_field_demands() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "our id(x:list any)=x\nmy xs:list (int,int)=[(1,2)]\nid xs",
        "my xs:list any=[(1,2)]\nmy ys:list (int,int)=xs",
        "my xs=[(1,2)]\nmy ys:list any=xs\nxs[0].1",
        "my xs=[(1,2)]\nxs[0].1\nmy ys:list any=xs",
        "my xs:list (list any)=[[(1,2)]]\nxs[0][0].1",
        "my xs:list (any,int)=[((1,2),true)]",
        "my xs:list (any,int)=[((1,2),3)]\nxs[0].0.1",
        "my xs:list {v:any}=[{v:(8,9),}]\nxs[0].v.1",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn explicit_any_preserves_mixed_list_items_in_either_order() {
    let src = "my xs:list any=[(1,2),true]
our get(xs:list any,i:int)=xs[i]
xs
get xs 0
get xs 1
get [true,(3,4)] 1
get [{a:1,},true] 0
get [just 1,false] 1
get [[1,2],3] 0";
    check(src, &[("get", "list any -> int -> any")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [
            "[(1, 2), true]",
            "(1, 2)",
            "true",
            "(3, 4)",
            "{a: 1}",
            "false",
            "[1, 2]"
        ]
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "my xs:list (int,int)=[(1,2),true]",
        "my xs:list any=[(1,2),true]\nxs[0].0",
        "my xs:list any=[(1,2),true]\nmy x:bool=xs[1]",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn explicit_any_joins_mixed_lists_and_spreads_into_fresh_lists() {
    let src = r#"my ints:list int=[1]
my pairs:list (int,int)=[(2,3)]
my xs:list any=[..ints,..pairs]
my ys:list any=[true,(4,5)]
my more:list any=[6]
my both:list any=[{say "a"; 7}]+[{say "b"; (8,9)}]
xs+ys
[..ys,..xs]
(xs+ys)[2]
[..xs,10][1]
(xs+more)[2]
both
both[1]"#;
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 128).unwrap(),
        [
            "[1, (2, 3), true, (4, 5)]",
            "[true, (4, 5), 1, (2, 3)]",
            "true",
            "(2, 3)",
            "6",
            "[7, (8, 9)]",
            "(8, 9)"
        ]
    );
    assert_eq!(out, b"a\nb\n");
    let lib = Prelude::standard().unwrap();
    // The unrelated top contributes no demand to this open append.
    let src = "my other:list any=[(1,2),true]\npub xs = [(1,2)] + [(1,2,3)]\nxs";
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [(
            "xs".into(),
            Some("list ((int, int) | (int, int, int))".into())
        )]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["[(1, 2), (1, 2, 3)]"]
    );
    for src in [
        "my a:list int=[1]\nmy b:list (int,int)=[(2,3)]\nmy both:list any=a+b",
        "my a:list any=[(1,2),true]\nmy b:list int=[3]\na+b",
        "my a:list any=[1]+[(2,3)]\nmy x:int=a[0]",
        "my a:list any=[(1,2),true]\nmy b:list int=[..a,3]",
        "my other:list any=[(1,2),true]\nmy fixed:list (int,int)=[(1,2)]\nfixed + [(1,2,3)]",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn explicit_any_spreads_count_logical_elements_and_skip_empty_runs() {
    let src = r#"our make(n:int):list any=[..(1..n),{say "once"; (4,5)},..(7..8)]
my xs=make 2
xs
make 0
builtin::length xs
xs[0]
xs[2]
xs[4]
xs.fold 0 (\s x -> s+1)"#;
    check(src, &[("make", "int -> [out] list any")]);
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 256).unwrap(),
        [
            "[1, 2, (4, 5), 7, 8]",
            "[(4, 5), 7, 8]",
            "5",
            "1",
            "(4, 5)",
            "8",
            "5"
        ]
    );
    assert_eq!(out, b"once\nonce\n");
}

#[test]
fn explicit_any_append_accepts_computed_lengths_and_preserves_bounds() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let src = "our cat(xs:list any,ys:list any)=xs+ys
my left:list any=if false: [1] else: [1,2]
my right:list any=if true: [(3,4),(5,6)] else: [(3,4)]
my joined=cat left right
joined
joined[2]
[..joined, false]
my $count=0
for x in joined:
    &count=$count+1
$count";
    check(src, &[("cat", "list any -> list any -> list any")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        [
            "[1, 2, (3, 4), (5, 6)]",
            "(3, 4)",
            "[1, 2, (3, 4), (5, 6), false]",
            "()",
            "4"
        ]
    );
    let make = "my xs:list any=[..(1..2),(4,5),..(7..8)]";
    for index in [-1, 5] {
        let result = compile(&format!("{make}\nxs[{index}]")).run(&mut Vec::new(), 128);
        assert!(
            matches!(result, Err(RunError::Abort(s)) if *s == format!("index {index} out of bounds for length 5"))
        );
    }
    let lib = Prelude::standard().unwrap();
    for narrow in ["xs[2].0", "my x:int=xs[0]", "my ys:list int=xs"] {
        assert!(
            lib.compile_script(format!("{make}\n{narrow}").into())
                .is_err(),
            "{narrow}"
        );
    }
}

#[test]
fn explicit_any_chooses_only_the_live_list_and_its_layout() {
    let src = r#"our pick(b:bool):list any=if b: [{say "left"; (1,2)}] else: [{say "right"; true},false]
my a=pick true
my b=pick false
a
b
builtin::length a
builtin::length b
a[0]
b[1]
a + b
[..b, ..a]"#;
    check(src, &[("pick", "bool -> [out] list any")]);
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 256).unwrap(),
        [
            "[(1, 2)]",
            "[true, false]",
            "1",
            "2",
            "(1, 2)",
            "false",
            "[(1, 2), true, false]",
            "[true, false, (1, 2)]"
        ]
    );
    assert_eq!(out, b"left\nright\n");
}

#[test]
fn explicit_any_joins_dynamic_lists_without_narrowing_their_items() {
    let src = "our make(n:int):list any=if n>1: [..(1..n),(3,4)] elsif n>0: [true] else: [{v:5,}]
make 2
make 1
make 0";
    check(src, &[("make", "int -> list any")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["[1, 2, (3, 4)]", "[true]", "[{v: 5}]"]
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "my xs:list any=if true: [(1,2)] else: [false]\nxs[0].0",
        "my xs:list any=if false: [(1,2)] else: [false]\nmy x:bool=xs[0]",
        "my a:list (int,int)=[(1,2)]\nmy b:list bool=[true]\nmy c:list any=if false: a else: b",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn explicit_any_keeps_the_whole_item_when_only_inner_shapes_differ() {
    let src = r#"our get(xs:list any,i:int)=xs[i]
my a:list any=[(1,(2,3)),(4,true)]
my b:list any=[{v:false,},{v:(5,6),}]
my c:list any=[[(7,8)],[true]]
get a 0
get a 1
get b 0
get b 1
get c 0
get c 1"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        [
            "(1, (2, 3))",
            "(4, true)",
            "{v: false}",
            "{v: (5, 6)}",
            "[(7, 8)]",
            "[true]"
        ]
    );
    let lib = Prelude::standard().unwrap();
    assert!(
        lib.compile_script("my a:list any=[(1,(2,3)),(4,true)]\na[0].0".into())
            .is_err()
    );
}

#[test]
fn explicit_any_reaches_nested_fields_without_widening_siblings() {
    let src = r#"our get(xs:list ((any,int),int))=xs[0].0.0
get [(((1,2),3),4)]
my p:list {v:{x:any,s:str},q:bool}=[{v:{x:(5,6),s:"abc",},q:true,}]
p[0].v.x
p[0].v.s
p[0].q
my a:list ((any,int),(int,any))=[(((7,8),9),(10,(11,12)))]
a[0].0.0
a[0].1.1"#;
    check(src, &[("get", "list ((any, int), int) -> any")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["(1, 2)", "(5, 6)", "\"abc\"", "true", "(7, 8)", "(11, 12)"]
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "my p:list ((any,int),int)=[(((1,2),true),4)]",
        "my p:list ((any,int),int)=[(((1,2),3),false)]",
        "my p:list ((any,int),int)=[(((1,2),3),4)]\np[0].0.0.1",
        "my p:list {v:{x:any}}=[{v:{x:(1,2),},}]\np[0].v.x.1",
        "my p:list ((any,int),int)=[(((1,2),3),4)]\nmy q:list (((int,int),int),int)=p",
        "my p:list (((int,int),int),int)=[(((1,2),3),4)]\nmy q:list ((any,int),int)=p",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn explicit_any_in_a_product_list_keeps_its_position_across_calls() {
    let src = r#"our get(xs:list (any,int),i:int)=xs[i].0
our next(xs:list (any,int),i:int)=xs[i].1+1
get [((1,2),3),(true,4)] 0
next [((1,2),3),(true,4)] 1
my p=[(false,5),((6,7),8)]
get p 0
get p 1
my q:list {v:any,w:int}=[{v:(1,2),w:35,},{v:true,w:7,}]
q[0].v
q[1].v
q[0].w+q[1].w"#;
    check(
        src,
        &[
            ("get", "list (any, int) -> int -> any"),
            ("next", "list (any, int) -> int -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["(1, 2)", "5", "false", "(6, 7)", "(1, 2)", "true", "42"]
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "my p:list (any,int)=[((1,2),3),(true,4)]\np[0].0.1",
        "our get(xs:list (any,int))=xs[0].1\nget [((1,2),3),(true,false)]",
        "our get(xs:list (any,int))=xs[0].1\nmy p:list ((int,int),int)=[((1,2),3)]\nget p",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn inferred_any_in_selected_lists_preserves_each_product_field() {
    let src = "our pick(b:bool,xs:list any)=if b: [(xs[0],1),((1,true),2)] else: [(3,4)]
my a=pick true [7]
my b=pick false []
a[0].1+a[1].1
case a: [_,..ys] -> ys[0].1+1, [] -> 0
case a: [x,..ys] -> (x.1,ys), [] -> (0,[])
my c = a+b
c[2].1+1
my d=[..b,..a]
d[2].0
d[1].1+1";
    check(src, &[("pick", "bool -> list any -> array (any, int)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["3", "3", "(1, [((1, true), 2)])", "5", "(1, true)", "2"]
    );

    let src =
        "our pick(b:bool,xs:list any)=if b: [{v:xs[0],w:1,},{w:2,v:(1,true),}] else: [{w:4,v:3,}]
my a=pick true [7]
my b=pick false [7]
a[0].w+b[0].w
a[1].v
case a: [x,..t] -> x.w+t[0].w, [] -> 0";
    check(
        src,
        &[("pick", "bool -> list any -> array {v: any, w: int}")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["5", "(1, true)", "3"]
    );
    let lib = Prelude::standard().unwrap();
    let prefix = "our pick(b:bool,xs:list any)=if b: [(xs[0],1),((1,true),2)] else: [(3,4)]
my a=pick false []";
    for body in [
        "a[0].0+1",
        "my bad:list (int,int)=a",
        "my bad:list (any,str)=a",
    ] {
        let src = format!("{prefix}\n{body}");
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn explicit_any_checks_selected_lists_at_annotated_boundaries() {
    let src = "our pick(b:bool,xs:list any):list (any,int)=if b: [(xs[0],1),((1,true),2)] else: []
our next(xs:list (any,int),i:int)=xs[i].1+1
my a=pick true [7]
my b=pick false []
next a 1
case b: [x,..ys] -> x.1, [] -> 0
b
my c:list (any,int)=b+a
c[0].0";
    check(
        src,
        &[
            ("pick", "bool -> list any -> list (any, int)"),
            ("next", "list (any, int) -> int -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["3", "0", "[]", "7"]
    );

    let src =
        "our pick(b:bool,xs:list any):list (list any)=if b: [[xs[0],(1,true)],[2]] else: [[3,4]]
my a=pick true [7]
my b=pick false [7]
a[0][1]
b[0][1]
builtin::length a[1]
case a: [x,..t] -> x[0], [] -> 0";
    check(src, &[("pick", "bool -> list any -> list (list any)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["(1, true)", "4", "1", "7"]
    );
}

#[test]
fn any_list_fields_in_records_keep_the_element_type_and_the_sibling_type() {
    let src = "our get(obj:{v:list any,n:int})=obj.v[0]
our next(obj:{v:list any,n:int})=obj.n+1
my obj:{v:list any,n:int}={v:[7,(2,true)],n:1,}
get obj
next obj
obj.v[1]";
    check(
        src,
        &[
            ("get", "{n: int, v: list any} -> any"),
            ("next", "{n: int, v: list any} -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["7", "2", "(2, true)"]
    );

    let src = "my $p:list {v:list any,n:int}=[{v:[7,(1,true)],n:1,},{n:2,v:[2],}]
for i in 0..1: {say: $p; &p[0]={n:$p[0].n+1,v:[$p[0].v[0],(i,true)],}}
$p[0].n
$p[0].v[1]";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["()", "3", "(1, true)"]
    );
    let src = "my obj:{v:array any,n:int}={v:[7,(2,true)],n:1,}\nobj.v[1]";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["(2, true)"]
    );

    let lib = Prelude::standard().unwrap();
    for src in [
        "my obj:{v:list any,n:int}={v:[7],n:1,}\nobj.v[0]+1",
        "our bad(obj:{v:list any,n:int})=obj.v[0]+1",
        "our bad(obj:{v:list any}):array any=obj.v",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn explicit_any_in_nested_lists_keeps_the_selected_inner_length() {
    let src = r#"our get(xs:list (list any),i:int,j:int)=xs[i][j]
my p:list (list any)=[[true],[(1,2),(3,4)]]
builtin::length p[0]
builtin::length p[1]
get p 0 0
get p 1 1
get [[1,(5,6)],[false,(7,8)]] 1 1"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["1", "2", "true", "(3, 4)", "(7, 8)"]
    );
    let lib = Prelude::standard().unwrap();
    assert!(
        lib.compile_script("my p:list (list any)=[[true],[(1,2)]]\nmy q:list int=p[1]".into())
            .is_err()
    );
}

#[test]
fn explicit_any_fields_do_not_equate_the_shapes_of_their_producers() {
    let src = r#"my a:list ((any,int),int)=[(((1,2),3),4),(((5,6,7),8),9)]
a[0].0.0
a[1].0.0
my b:list {v:any,w:int}=[{v:[(1,2)],w:3,},{v:[true],w:7,}]
b[1].v
b[0].v
b[0].w+b[1].w
my c:list (any,int)=[({y:true,},3),({x:42,},6)]
c[1].0
c[0].0"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        [
            "(1, 2)",
            "(5, 6, 7)",
            "[true]",
            "[(1, 2)]",
            "10",
            "{x: 42}",
            "{y: true}"
        ]
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "my a:list (any,int)=[((1,2),3),((4,5,6),7)]\nmy b:(int,int)=a[0].0",
        "my a:list (any,int)=[((1,2),3),((4,5,6),false)]",
        "my a:(any,int)=((1,2),3)\nmy b:((int,int),int)=a",
        "my a:{x:any}={x:1,}\nmy b:{x:int}=a",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn explicit_any_and_fixed_fields_project_the_written_record_columns() {
    let src = r#"our get(xs:list {v:any})=xs[0].v
get [{other:true,v:(3,4),}]
my a:list {v:any}=[{other:{a:(1,2),},v:[(5,6)],}]
a[0].v
my b:list {x:int,z:str}=[{a:{say "once"; false},x:2,b:(3,4),z:"hi",zz:9,}]
b[0].x
b[0].z"#;
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 256).unwrap(),
        ["(3, 4)", "[(5, 6)]", "2", "\"hi\""]
    );
    assert_eq!(out, b"once\n");
    let lib = Prelude::standard().unwrap();
    for src in [
        "my a:list {v:int}=[{a:1,z:2,}]",
        "my a:list {v:int}=[{v:true,other:false,}]",
        "my a:list {v:any}=[{v:1,other:false,}]\na[0].other",
        "my a:list {v:int,other:bool}=[{v:1,other:false,}]\nmy b:list {v:int}=a",
        "our get(xs:list {v:any})=xs[0].v\nmy a:list {v:any,other:bool}=[{v:1,other:false,}]\nget a",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn explicit_any_keeps_the_argument_computation_and_return_row() {
    let src = "our give(x:[_] any)=x
our ignore(x:[_] any)=4
our wrap(v:any):[] any=v
give {say 1; 3}
ignore {say 2; 5}
wrap false";
    check(
        src,
        &[
            ("give", "any ['r[_]] -> ['r] any"),
            ("ignore", "any ['r[_]] -> int"),
            ("wrap", "any -> any"),
        ],
    );
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 128).unwrap(),
        ["3", "4", "false"]
    );
    assert_eq!(out, b"1\n");
}

#[test]
fn explicit_any_respects_shadowing_and_junction_values() {
    check(
        "type any = int\nour f(x:any)=x\nf 2",
        &[("f", "int -> int")],
    );
    for src in [
        "type any = int\nour f(x:any)=x\nf true",
        "enum any = hi\nour f(x:any)=x\nf 1",
    ] {
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(src.into())
                .is_err(),
            "{src}"
        );
    }
    let src = "our pick(x:any)=if any [true,false]: x else: 1\npick 3";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["3"]);
}

#[test]
fn explicit_any_cannot_select_a_field_or_companion_from_the_initializer() {
    let lib = Prelude::standard().unwrap();
    let prefix = "struct R 'a {n:'a}\nstruct H {n:int}";
    for body in [
        "my v:any = R {n:7}\nv.n",
        "my id(v:any)=v\n(id {n:7,}).n",
        "my xs:list any = [H {n:7}]\nxs.map (\\p -> p.n)",
        "my $xs:list any = []\n&xs = [R {n:7}]\n$xs[0].n",
        "my f(x:opt any)=case x: just a -> a.n, _ -> 0\nf (just (R {n:7}))",
        "my v:any = \"abc\"\nv.len",
        "my starts(v:any)=v.starts_with \"a\"\n7",
    ] {
        let src = format!("{prefix}\n{body}");
        assert_eq!(
            lib.compile_script(src.clone().into())
                .err()
                .expect(&src)
                .cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn explicit_any_cannot_select_a_method_by_its_argument() {
    let prefix = "role Pick 'a 'k:
    type v
    our a.pick: 'k -> v
struct c {n:int} with:
    impl Pick int:
        type v=int
        our p.pick x=x+p.n
my obj=c {n:1}";
    let lib = Prelude::standard().unwrap();
    for body in [
        "our bad(x:any)=obj.pick x",
        "my a:any=1\nobj.pick a",
        "my f o x=o.pick x\nmy a:any=1\nf obj a",
    ] {
        let src = format!("{prefix}\n{body}");
        assert_eq!(
            lib.compile_script(src.clone().into())
                .err()
                .expect(&src)
                .cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn explicit_any_at_callback_boundaries_preserves_the_promised_arrow() {
    let src = r#"our run(f:any -> int)=f (true,2)
our mask(f:int -> any)=f 3
our apply(f:any -> any,x:any)=f x
run (\_ -> 4)
mask (\x -> x)
apply (\x -> x) "text""#;
    check(
        src,
        &[
            ("run", "(any -> ['e] int) -> ['e] int"),
            ("mask", "(int -> ['e] any) -> ['e] any"),
            ("apply", "(any -> ['e] any) -> any -> ['e] any"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["4", "3", r#""text""#]
    );
}

#[test]
fn explicit_any_checks_both_directions_of_callback_subtyping() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "our bad(f:int -> any):int=f 1",
        "our bad(f:int -> any)=(f 1).0",
        "our bad(f:int -> any)=(f 1)+2",
        "our mask(f:int -> any)=f 3\nour bad():int=mask (\\x -> x)",
        "my inc(n:int)=n+1\nour run(f:any -> int)=f 3\nrun inc",
        "my inc(n:int)=n+1\nour unused(f:any -> int)=1\nunused inc",
        "my id x=x\nmy f:int -> any=id\nmy bad:int=f 3",
        "my inc(n:int)=n+1\nmy bad:any -> int=inc",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn explicit_any_on_a_stored_arrow_accepts_a_wider_result() {
    let src = r#"my drop(x:any)=3
my id x=x
my call:any -> int=drop
my mask:int -> any=id
call true
mask 4"#;
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["3", "4"]);
}

#[test]
fn explicit_any_keeps_callback_effects_and_payloads() {
    let src = r#"our call(f:int -> [_] any)=f 2
call (\x -> {say x; (x,true)})"#;
    check(src, &[("call", "(int -> ['e[_]] any) -> ['e] any")]);
    let mut out = Vec::new();
    assert_eq!(compile(src).run(&mut out, 64).unwrap(), ["(2, true)"]);
    assert_eq!(out, b"2\n");
    check(
        "type any=int\nour apply(g:any -> int)=g 1\napply (\\n -> n+1)",
        &[("apply", "(int -> ['e] int) -> ['e] int")],
    );
}
