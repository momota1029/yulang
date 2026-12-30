//! Structural value flow and latent effect rows share one SCC solver.
use super::*;

#[path = "products/companions.rs"]
mod companions;
#[path = "products/mixed.rs"]
mod mixed;
#[path = "products/positions.rs"]
mod positions;

const EFFECTS: &str = "act ask:
    our get: () -> int
act log:
    our emit: () -> int
my fetch x = ask::get()
my send x = log::emit()
my inside(a: [ask] _) = catch a: ask::get(), k -> 1
my outside(a: [ask] _) = catch a: ask::get(), k -> 2
";
const RUN: &str = "{run: 'a -> ['e] 'b} -> 'a -> ['e] 'b";

#[test]
fn recursive_tuple_reads_keep_the_demand_until_the_width_is_known() {
    check(
        "our swap p b = if b: p.0 else: swap (p.1,p.0) true",
        &[("swap", "('a, 'b) -> bool -> ('a | 'b)")],
    );
    let bad = "our swap p b = if b: p.2 else: swap (p.1,p.0) true
our bad () = swap (1,2) true";
    let err = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn named_reads_reopen_for_each_receiver_without_erasing_its_identity() {
    let src = r#"struct A {x:int,y:int}
struct B {y:bool,x:str}
struct C 'a {x:'a}
my get p=p.x
pub read ()=(get (A {x:3,y:4}),get (B {y:true,x:"txt"}),get (C {x:false}),get {x:8,})
read()"#;
    check(src, &[("read", "() -> (int, str, bool, int)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#"(3, "txt", false, 8)"#]
    );
}

#[test]
fn field_reads_survive_a_nested_alias_and_a_fold_callback() {
    let src = r"struct Cell 'a {item:'a}
struct Point {x:int,y:int}
my coords ps=ps.map: \c ->
    my p=c.item
    (p.x,p.y)
pub read ()=coords [Cell {item:Point {x:7,y:1}}]
read()";
    check(src, &[("read", "() -> list (int, int)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 512).unwrap(),
        ["[(7, 1)]"]
    );
}

#[test]
fn a_read_cannot_replace_an_explicit_row_or_supply_an_absent_field() {
    let prelude = Prelude::standard().unwrap();
    for binding in [
        "my get (p:{x:int})=p.x",
        "my get {x}=x",
        "my get p=\n    my q:{x:int}=p\n    q.x",
        "my get p=\n    my {x}=p\n    (x,p.x)",
        "my take (q:{x:int})=q.x\nmy get p=(take p)+p.x",
        "my take (q:{x:int})=q.x\nmy get p=p.x+(take p)",
        "my get p=p.missing",
        "my get p=if p.x: 1 else: 0",
    ] {
        for call in ["get v", "my unused()=get v\n42", "[v].map get"] {
            let src = format!("struct A {{x:int,y:int}}\n{binding}\nmy v=A {{x:3,y:4}}\n{call}");
            let err = prelude
                .compile_script(src.as_str().into())
                .err()
                .unwrap_or_else(|| panic!("{src}"));
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn an_unrelated_declared_field_cannot_delay_a_record_alias_past_its_reader() {
    let src = r"struct Graph {cols:int, values:array int}
struct Another {graph:Graph}
my measure(g:Graph)={graph:g,}
pub read x=
    my obj=measure x
    my g=obj.graph
    (g.cols,g.values[0])
read (Graph {cols:7,values:[3]})";
    for code in [
        src.to_owned(),
        src.replace("struct Another {graph:Graph}\n", ""),
    ] {
        check(&code, &[("read", "Graph -> (int, int)")]);
        assert_eq!(compile(&code).run(&mut Vec::new(), 64).unwrap(), ["(7, 3)"]);
    }
    let invalid = src.replace("g.cols,", "if g.cols: 1 else: 0,");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(invalid.into())
            .is_err()
    );
}

#[test]
fn opening_a_product_connects_only_the_selected_callback() {
    let src = format!(
        "{EFFECTS}our pack f g = (f,g)
our unpack ((f,g)) x = f x
our through x = unpack (pack fetch send) x
our store f g = {{run: f, other: g}}
our use_run r x = r.run x
our selected x = use_run (store fetch send) x
our via_pattern {{run}} x = inside (run x)
our local r x = {{
    my {{run}} = r
    run x
}}
our chosen x = via_pattern (store fetch send) x
our caught x = outside (chosen x)
outside (through 1)
outside (selected 1)
caught 1
outside (local (store fetch send) 1)"
    );
    check(
        &src,
        &[
            ("pack", "'a -> 'b -> ('a, 'b)"),
            ("unpack", "('a -> ['e] 'b, any) -> 'a -> ['e] 'b"),
            ("through", "any -> [ask] int"),
            ("store", "'a -> 'b -> {other: 'b, run: 'a}"),
            ("use_run", RUN),
            ("selected", "any -> [ask] int"),
            (
                "via_pattern",
                "{run: 'a -> ['e] 'b} -> 'a -> ['e] ('b | int)",
            ),
            ("local", RUN),
            ("chosen", "any -> [ask] int"),
            ("caught", "any -> int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["2", "2", "2", "2"]
    );
}

#[test]
fn callback_positions_keep_independent_signed_inputs() {
    use yu_core::effect::{Mark, infer::Row};
    let src = "our both r x = (r.right x, r.left x)";
    check(
        src,
        &[(
            "both",
            "{left: 'a -> ['e] 'b, right: 'a -> ['e1] 'c} -> 'a -> ['e, 'e1] ('c, 'b)",
        )],
    );
    let script = compile(src);
    let left: Row = [Mark {
        parent: 5,
        op: 7,
        weight: vec![-2],
    }]
    .into();
    let right: Row = [Mark {
        parent: 5,
        op: 7,
        weight: vec![3],
    }]
    .into();
    let out = script.schemes()[0]
        .1
        .activate(&[left.clone(), right.clone()], &[Row::new(), Row::new()])
        .unwrap();
    assert_eq!(out.steps, [Row::new(), &left | &right]);
    assert_eq!(out.protected[0].iter().next().unwrap().weight, [1, -2]);
    assert_eq!(out.protected[1].iter().next().unwrap().weight, [1, 3]);
}

#[test]
fn nested_fields_and_computation_arguments_are_distinct() {
    check(
        "our nest {inner: {run}} x = run x
our call r x = r.inner.run x
our pair ((f,g)) x = f (g x)
our chain r x = r.run (r.fetch x)",
        &[
            ("nest", "{inner: {run: 'a -> ['e] 'b}} -> 'a -> ['e] 'b"),
            ("call", "{inner: {run: 'a -> ['e] 'b}} -> 'a -> ['e] 'b"),
            (
                "pair",
                "('a ['e] -> ['d] 'b, 'c -> ['e] 'a) -> 'c -> ['d, 'e?] 'b",
            ),
            (
                "chain",
                "{fetch: 'a -> ['e] 'b, run: 'b ['e] -> ['d] 'c} -> 'a -> ['d, 'e?] 'c",
            ),
        ],
    );
    let src = format!(
        "{EFFECTS}our staged(f, g: _ -> [_] _, x: [_] _) = {{run: f,}}.run g(x)
my id x = x
staged(id, inside, ask::get())
staged(inside, id, ask::get())"
    );
    check(&src, &[("staged", STAGED)]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["1", "1"]);
}

#[test]
fn discarded_fields_are_strict_but_the_leftmost_callback_wins() {
    let src = format!(
        "{EFFECTS}our strict x = {{run: fetch, run: log::emit(),}}.run x
our ordered x = {{..{{run: fetch,}}, run: send}}.run x
my handle_log(a: [log] _) = catch a: log::emit(), k -> 99
handle_log (outside (strict 0))
outside (ordered 0)"
    );
    check(
        &src,
        &[
            ("strict", "any -> [ask, log] int"),
            ("ordered", "any -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["99", "2"]
    );
}

#[test]
fn joins_only_promise_fields_present_on_every_path() {
    check(
        "our maybe r b = (r.a, if b: r else: ({a: 1, extra: true}))
our direct r b = (if b: r else: ({a: 1, extra: true})).extra
our both b = if b: ({x: true, a: 1}) else: ({b: 2, x: false})",
        &[
            ("maybe", "{a: 'a} -> bool -> ('a, {a: ('a | int)})"),
            ("direct", "{extra: 'a} -> bool -> ('a | bool)"),
            ("both", "bool -> {x: bool}"),
        ],
    );
    let src = "our read r = r.a
our bad b = read (if b: ({a: 1, x: 2}) else: ({x: 3,}))";
    let err = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn explicit_mismatches_in_unused_bodies_are_not_opaque_schemes() {
    for source in [
        "our pair ((x,y)) = x\nour bad x = pair (x,)",
        "our get r = r.run 0\nour bad x = get {run:1,}",
        "our foo x = {x:1,}\nour bad x = (foo x).x 0",
        "our wrong x = (x,).1",
        "our get r = r.run\nour bad x = get 1",
    ] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(source.into())
            .err()
            .unwrap_or_else(|| panic!("accepted {source}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{source}");
    }
}

#[test]
fn fields_precede_methods_and_the_call_belongs_to_the_next_receiver() {
    let src = "act p:
    our get: () -> int
    our stop(a: [p] _) = catch a:
        get(), k -> 42
        v -> v
my fetch x = p::get()
my mk x = {run: fetch,}
our field x = {stop: x,}.stop
our lookup r = r.stop
our method x = (mk x).run(x).stop
method 1
field true";
    check(
        src,
        &[
            ("field", "'a -> 'a"),
            ("lookup", "{stop: 'a} -> 'a"),
            ("method", "any -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["42", "true"]
    );
}

#[test]
fn condensing_a_cycle_keeps_each_incoming_field_and_row() {
    let left = "our left_call r x b = if b: r.first x else: right_call r x true";
    let right = "our right_call r x b = if b: r.second x else: left_call r x true";
    let ty = "{first: 'a -> ['e] 'b, second: 'a -> ['e1] 'c} -> 'a -> bool -> ['e, 'e1] ('b | 'c)";
    let l = ("left_call", ty);
    let r = ("right_call", ty);
    check(&format!("{left}\n{right}"), &[l, r]);
    check(&format!("{right}\n{left}"), &[r, l]);
}

#[test]
fn products_cross_recursive_edges_without_losing_visibility() {
    let src = format!(
        "{EFFECTS}our left r x b = if b: r.run x else: right r x
our right r x = left r x true
our done x = right {{run: fetch,}} x
outside (done 0)"
    );
    check(
        &src,
        &[
            ("left", "{run: 'a -> ['e] 'b} -> 'a -> bool -> ['e] 'b"),
            ("right", RUN),
            ("done", "any -> [ask] int"),
        ],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["2"]);
    let protected = format!(
        "{EFFECTS}our alt r n = if n == 0: inside (r.run 1) else: alt r (n - 1)
outside (alt {{run:fetch,}} 3)"
    );
    assert_eq!(
        compile(&protected).run(&mut Vec::new(), 128).unwrap(),
        ["2"]
    );
}

#[test]
fn recursive_moves_read_all_fields_before_writing_any_destination() {
    let src = "our countdown p = if p.n == 0: p.x - p.y else: countdown {x:p.y, y:p.x, n:p.n - 1}
countdown {x: 10, y: 3, n: 10001}
our swap p b = if b: p.0 - p.1 else: swap (p.1,p.0) true
swap (10, 3) false
our test p = if p.a == 0: p.b else: 1 + test {a: p.a - 1, b: p.b}
test {a:3, b:6}";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["-7", "-7", "9"]
    );
}

#[test]
fn singleton_tuple_is_distinct_from_grouping_even_in_an_export() {
    let src = "our one x = (x,)
our unwrap ((x,)) = x
our project f x = (f,).0 x
our data = {z: (true,), a: 1}
one 1
unwrap data.z";
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types[0].1.as_deref(), Some("'a -> ('a,)"));
    assert_eq!(types[1].1.as_deref(), Some("('a,) -> 'a"));
    assert_eq!(types[2].1.as_deref(), Some(APPLY));
    assert_eq!(types[3].1.as_deref(), Some("{a: int, z: (bool,)}"));
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["(1,)", "true"]
    );
}

#[test]
fn tuple_struct_positions_use_the_declared_fields() {
    let src = "struct pair(int, str)
our first(p: pair) = p.0
our second(p: pair) = p.1
first (pair(3, \"four\"))
second (pair(3, \"four\"))";
    check(src, &[("first", "pair -> int"), ("second", "pair -> str")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["3", "\"four\""]
    );
}

#[test]
fn tuple_struct_positions_are_not_named_fields_or_other_payloads() {
    for src in [
        "struct pair(int, int)\n(pair(3, 4)).item0",
        "struct named {item0:int}\n(named {item0:3,}).0",
        "enum choice:\n    pair int int\n(choice::pair(3, 4)).0",
        "struct one(int)\nstruct other(int)\nour read(p: one) = p.0\nread (other 3)",
    ] {
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(src.into())
                .is_err(),
            "{src}"
        );
    }
}

#[test]
fn tuple_struct_positions_compose_across_nominal_type_arguments_and_joins() {
    let src = "struct flipped 'a 'b ('b, 'a)
struct leaf(int, str)
struct tree(leaf)
our choose(b: bool) = (if b: tree(leaf(3, \"four\")) else: tree(leaf(5, \"six\"))).0.1
my p = flipped(\"left\", 2)
p.0
p.1
choose true
choose false";
    check(src, &[("choose", "bool -> str")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["\"left\"", "2", "\"four\"", "\"six\""]
    );
}

#[test]
fn tuple_struct_positions_keep_the_receiver_and_selected_callback_effects() {
    let src = "act ask:
    our get: () -> int
struct action(int -> [ask] int)
my fetch(x: int) = x + ask::get()
our build() = {say 7; action(fetch)}
our read (x: int) = (build()).0 x
catch read 2: ask::get(), k -> k 40";
    check(
        src,
        &[
            ("build", "() -> [out] action"),
            ("read", "int -> [ask, out] int"),
        ],
    );
    let mut stdout = Vec::new();
    assert_eq!(compile(src).run(&mut stdout, 128).unwrap(), ["42"]);
    assert_eq!(stdout, b"7\n");
}

#[test]
fn positional_aliases_can_be_projected_in_the_same_body() {
    let src = "struct inner(int)
struct outer(inner)
our nominal(x: outer) =
    my part = x.0
    part.0
our structural () =
    my part = ((7,),).0
    part.0
nominal (outer(inner(5)))
structural()";
    check(
        src,
        &[("nominal", "outer -> int"), ("structural", "() -> int")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["5", "7"]);
}

#[test]
fn tuple_struct_positions_preserve_constructor_visibility() {
    let src = "mod m:
    pub struct point(int)
    pub make x = point(x)
(m::make 4).0";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["4"]);

    let hidden = src
        .replace("pub struct", "my struct")
        .replace("m::make 4", "m::point(4)");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(hidden.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::Unknown("point".into()));
}

#[test]
fn tuple_struct_positions_report_the_missing_position_at_the_dot() {
    let src = "struct pair(int, int)\n(pair(3, 4)).2";
    let err = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
    assert_eq!(&src[err.range], ".2");
    let shape = err.shape.unwrap();
    assert_eq!(shape.actual, "pair");
    assert_eq!(shape.required, "tuple field .2");
}

#[test]
fn a_named_nominal_field_alias_supplies_the_receiver_of_the_next_dot() {
    let src = "struct inner {n:int}
struct outer {inside:inner}
our read(p:outer) =
    my q=p.inside
    q.n
read (outer {inside:inner {n:7}})";
    check(src, &[("read", "outer -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["7"]);
}

#[test]
fn a_named_nominal_receiver_alias_preserves_the_nested_field_binder() {
    let src = "struct inner {f:'b -> 'b}
struct outer {inside:inner}
my id x=x
our use_both(p: outer) =
    my q = p.inside
    my f = q.f
    (f true, f 4)
use_both (outer {inside:inner {f:id}})";
    check(src, &[("use_both", "outer -> (bool, int)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(true, 4)"]
    );
}

#[test]
fn a_named_nominal_field_alias_keeps_the_companion_method_scheme() {
    let src = "struct inner {n:int} with:
    our q.size = q.n
struct outer {inside:inner}
our read(p:outer) =
    my q=p.inside
    q.size
read (outer {inside:inner {n:7}})";
    check(src, &[("read", "outer -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["7"]);
}

#[test]
fn a_named_parameter_field_alias_preserves_its_declared_nominal_type() {
    let src = "struct inner {n:int}
struct holder 'a {val:'a}
our read(p:holder inner) =
    my q=p.val
    q.n
read (holder {val:inner {n:7}})";
    check(src, &[("read", "holder (inner) -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["7"]);
}

#[test]
fn named_struct_constructor_evaluates_the_whole_record_before_projecting() {
    let source = "struct point { x: int, y: int }
our stamp(i: int) = {say i; i}
our make() = point { y: stamp 1, extra: stamp 2, x: stamp 3 }
make()";
    let mut stdout = Vec::new();
    assert_eq!(
        compile(source).run(&mut stdout, 128).unwrap(),
        ["point { x: 3, y: 1 }"]
    );
    assert_eq!(stdout, b"1\n2\n3\n");

    let source = "struct point { x: int, y: int }
my stamp(i: int) = {say i; i}
my supply() = {x:stamp 4,y:stamp 5,extra:stamp 6}
my r = {x:stamp 3, ..supply(), extra:stamp 7}
(point r).x";
    let mut stdout = Vec::new();
    assert_eq!(compile(source).run(&mut stdout, 128).unwrap(), ["3"]);
    assert_eq!(stdout, b"3\n4\n5\n6\n7\n");
}

#[test]
fn named_struct_constructor_width_does_not_hide_invalid_required_fields() {
    let before = "struct point { x: int, y: int }\nour make() = point ";
    for record in [
        "{ x: 1, extra: true, another: 0 }",
        "{ x: true, y: 2, extra: 0 }",
    ] {
        let source = format!("{before}{record}\n7");
        let error = Prelude::standard()
            .unwrap()
            .compile_script(source.clone().into())
            .err()
            .unwrap();
        assert_eq!(error.cause, Cause::InconsistentTypes);
        assert!(source[error.range].contains(record));
    }
    let source = format!("{before}{{ x: 1, y: 2, extra: true }}\nmake().extra");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(source.into())
            .is_err()
    );
}

#[test]
fn record_struct_width_does_not_change_enum_payloads() {
    let before = "enum answer:\n    got { x:int }\n";
    compile(&format!("{before}answer::got {{x:1}}"));
    let source = format!("{before}answer::got {{x:1,z:2}}");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::InconsistentTypes);
}

#[test]
fn an_aborting_extra_struct_field_still_stops_evaluation() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let source = "struct point { x: int }
point { x: {say 1; 1}, extra: builtin::abort \"extra ran\", later: {say 2; 2} }
say 3";
    let mut stdout = Vec::new();
    assert!(matches!(
        compile(source).run(&mut stdout, 128),
        Err(RunError::Abort(msg)) if &*msg == "extra ran"
    ));
    assert_eq!(stdout, b"1\n");
}

#[test]
fn a_generic_struct_infers_its_parameter_from_the_retained_field() {
    let source = r#"struct box 'a { value:'a }
my b = box { value:"hello", extra: true }
b
b.value"#;
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        [r#"box { value: "hello" }"#, r#""hello""#]
    );
}

#[test]
fn a_closed_child_keeps_its_checked_arrow_and_the_parent_parameters() {
    for declarations in [
        "struct reader {f:int -> int}\nstruct state 'a {apply:reader,value:'a}",
        "struct state 'a {apply:reader,value:'a}\nstruct reader {f:int -> int}",
        "struct reader {f:int -> int}\ntype fixed = reader\nstruct state 'a {apply:fixed,value:'a}",
        "struct reader 't {f:'t -> 't}\ntype fixed = reader int\nstruct state 'a {apply:fixed,value:'a}",
    ] {
        let source = format!(
            "{declarations}
my plus (x:int) (y:int) = x+y
our wrap v = state {{apply:reader {{f:plus 4}},value:v}}
my n = wrap 5
n.apply.f n.value"
        );
        check(&source, &[("wrap", "'a -> state 'a")]);
        assert_eq!(compile(&source).run(&mut Vec::new(), 128).unwrap(), ["9"]);
    }
}

#[test]
fn an_uncalled_constructor_still_requires_its_declared_child() {
    let source = "struct Key {x:int}
struct Alien {x:int}
struct Box 'a {key:Key, value:'a}
our wrap v = Box {key:Alien {x:3},value:v}
say 1";
    let issue = Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .err()
        .expect("accepted a different nominal child with the same fields");
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn an_uncalled_parent_checks_the_partial_application_in_its_child() {
    for (body, cause) in [
        ("x < y", Cause::InconsistentTypes),
        ("x+y+ask::read()", Cause::UndeclaredEffect("ask".into())),
    ] {
        let source = format!(
            "act ask:
    our read: () -> int
struct reader {{f:int -> int}}
struct state 'a {{apply:reader,value:'a}}
my plus (x:int) (y:int) = {body}
our wrap v = state {{apply:reader {{f:plus 4}},value:v}}
say 1"
        );
        let issue = Prelude::standard()
            .unwrap()
            .compile_script(source.into())
            .err()
            .expect("unchecked function stored in the child");
        assert_eq!(issue.cause, cause, "{body}");
    }
}

#[test]
fn a_saved_comparator_constrains_even_an_unused_projection() {
    let source = r#"enum pair 'k 'v = box 'k 'v | vacant
struct checked 'k 'v 'e { less:'k -> ['e] 'k -> ['e] bool, value:pair 'k 'v }
my make less x = checked {less:less,value:x}
my lt (x:int) (y:int) = x < y
my a = make lt (pair::box 2 "b")
our query (m:checked 'k 'v 'e) k =
    case m.value:
        pair::box here v -> m.less k here
        pair::vacant -> false
"#;
    assert_eq!(
        compile(&format!("{source}query a 1"))
            .run(&mut Vec::new(), 256)
            .unwrap(),
        ["true"]
    );
    for receiver in ["a", "(make lt pair::vacant)"] {
        let bad = format!("{source}our bad () = query {receiver} \"x\"\nsay 1");
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(bad.into())
                .is_err()
        );
    }
}

#[test]
fn covariant_fixed_product_joins_export_both_arities() {
    let source = include_str!("../fixtures/fixed-product-join.yu");
    check(
        source,
        &[
            ("forward", "bool -> ((int,) | (int, int))"),
            ("reverse", "bool -> ((int, int) | (int,))"),
            ("by_case", "int -> ((int,) | (int, int))"),
            ("dynamic", "int -> [out] ((int,) | (int, int))"),
            ("recursive", "int -> ((int,) | (int, int))"),
        ],
    );
    let mut bytes = Vec::new();
    assert_eq!(
        compile(source).run(&mut bytes, 65536).unwrap(),
        ["((1,), (1, 2), (1, 2), (1,), (1,), (1, 2), (3,), (0, 1), (4,), (-1, 0), (1,), (1, 2))"]
    );
    assert_eq!(bytes, b"3\n0\n4\n0\n");
}

#[test]
fn fixed_product_joins_check_dormant_consumers_after_reopening() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "our f b = if b: (1,) else: (1,2)\nour g b={my x:(int,int)=f b;2}\nsay 3",
        "our f b = if b: (1,) else: (1,2)\nour g(b:bool):(int,int)=f b\nsay 3",
        "our f b = if b: (1,) else: (1,2)\nmy take(x:(int,int))=x\nour g b=take (f b)\nsay 3",
        "our f b = if b: (1,) else: (1,2)\nour g b={my x:(int,int)=f b;2}\ng false",
        "our f b = if b: ((1,),7) else: ((1,2),8)\nour g b={my x:((int,int),int)=f b;2}\nsay 3",
        "our f b = if b: (1,) else: ({x:2,})\nour g b={my x:(int,)=f b;2}\nsay 3",
    ] {
        let issue = lib.compile_script(source.into()).err().expect(source);
        assert!(
            matches!(issue.cause, Cause::Arity | Cause::InconsistentTypes),
            "{source}: {issue:?}"
        );
    }
}

#[test]
fn a_numeric_projection_requires_the_position_of_every_supplied_tuple() {
    let lib = Prelude::standard().unwrap();
    for source in [
        include_str!("../fixtures/missing-joined-position.yu"),
        "our g b=(if b: (1,) else: (1,2)).1\nsay 3",
        "our g b=(if b: (1,2) else: (1,)).1\nsay 3",
        "our f b=if b: (1,) else: (1,2)\nour g b={my alias=f b;alias.1}\nsay 3",
        "our f b=if b: (1,) else: (1,2)\nmy identity x=x\nour g b=(identity (f b)).1\nsay 3",
    ] {
        let issue = lib.compile_script(source.into()).err().expect(source);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}: {issue:?}");
        assert_eq!(&source[issue.range], ".1", "{source}");
    }
    let source =
        "our f b=if b: (1,) else: (1,2)\nour second p=p.1\n(second (1,2), second (3,4,5), (7,).0)";
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        ["(2, 4, 7)"]
    );
    // A supplied tuple width in an unrelated function is not a lower
    // bound of the receiver. A generic numeric selector remains open.
    let source = "our f b=if b: (1,) else: (1,2)\nour next p=p.1\nnext (1,2)";
    assert_eq!(compile(source).run(&mut Vec::new(), 128).unwrap(), ["2"]);
}

#[test]
fn same_width_products_and_record_width_keep_their_previous_join() {
    check(
        "our f b=if b: (1,\"a\") else: (2,3)\n(f true,f false)",
        &[("f", "bool -> (int, int | str)")],
    );
    check(
        "our f b = if b: ({x:1,}) else: ({x:2,y:3})\nour g b=(f b).x\n(g true,g false)",
        &[("f", "bool -> {x: int}"), ("g", "bool -> int")],
    );
    check(
        "our f b=if b: [(1,2)] else: [(3,4)]\n(f true,f false)",
        &[("f", "bool -> array (int, int)")],
    );
    for arms in [
        "if b: [(1,)] else: [(1,2)]",
        "case b: true -> [(1,)], false -> [(1,2)]",
    ] {
        let source = format!("our f(b:bool) = {arms}");
        check(
            &format!("{source}\n(f true,f false)"),
            &[("f", "bool -> array ((int,) | (int, int))")],
        );
        for read in ["(f true)[0].0", "case f false: [(x,y),..] -> x, _ -> 0"] {
            let src = format!("{source}\n{read}");
            assert!(
                Prelude::standard()
                    .unwrap()
                    .compile_script(src.clone().into())
                    .is_err(),
                "{src}"
            );
        }
    }
    for arms in [
        "if b: [((1,2),3)] else: [(1,(2,3))]",
        "case b: true -> [((1,2),3)], false -> [(1,(2,3))]",
    ] {
        check(
            &format!("our f(b:bool) = {arms}\n(f true,f false)"),
            &[(
                "f",
                "bool -> array ((int | (int, int)), (int | (int, int)))",
            )],
        );
    }
}

#[test]
fn fixed_product_alternatives_can_pass_through_an_ordinary_call() {
    let source = "our f b = if b: (1,) else: (1,2)\nmy identity x=x\nour g b=identity (f b)\n(g true,g false)";
    check(
        source,
        &[
            ("f", "bool -> ((int,) | (int, int))"),
            ("g", "bool -> ((int,) | (int, int))"),
        ],
    );
    assert_eq!(
        compile(source).run(&mut Vec::new(), 65536).unwrap(),
        ["((1,), (1, 2))"]
    );
}

#[test]
fn branch_heads_from_a_pattern_or_call_remain_alternatives() {
    for branches in [
        "just v -> v, nil -> 0",
        "nil -> 0, just v -> v",
        "just v -> id v, nil -> 0",
    ] {
        let decl = format!("my id x=x\nour f(z:opt (list int))=case z: {branches}");
        check(&decl, &[("f", "opt (list int) -> (int | list int)")]);
        let source = format!("{decl}\n(f (just [1]), f nil)");
        assert_eq!(
            compile(&source).run(&mut vec![], 65536).unwrap(),
            ["([1], 0)"]
        );
    }
    check(
        "my id x=x\nour f(b:bool)(x:(int,int))(y:int)=if b: id x else: id y",
        &[("f", "bool -> (int, int) -> int -> (int | (int, int))")],
    );
    check(
        "our f(b:bool)(x:list int)=if b: x else: (1,2)",
        &[("f", "bool -> list int -> (list int | (int, int))")],
    );
}

#[test]
fn a_list_and_a_tuple_cannot_supply_each_others_operations() {
    let lib = Prelude::standard().unwrap();
    for expr in [
        "row.0",
        "row[0]",
        r"row.map (\v -> v)",
        r"row.fold 0 (\s _ -> s+1)",
    ] {
        let src =
            format!("pub f(b:bool)(xs:list int)=\n    my row=if b: xs else: (1,2)\n    {expr}\n0");
        let err = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        if expr == "row.0" {
            assert_eq!(&src[err.range], ".0");
        }
    }
    for expr in ["row.n", "case row: [v,..] -> v, [] -> 0"] {
        let src = format!("pub f(row:(int,int))={expr}\n0");
        let err = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn a_tuple_demand_reaches_the_record_alternative_through_an_index() {
    let lib = Prelude::standard().unwrap();
    for start in [
        "pub f(b:bool)(x:list (int,int))(y:list {n:int})=\n    my v=if b: x[0] else: y[0]",
        "pub f(x:(int,int))(y:{n:int})=\n    my v=case [just x,just y][0]: just w -> w, nil -> x",
    ] {
        for demand in ["my (a,b)=v", "my a:(int,int)=v"] {
            let src = format!("{start}\n    {demand}\n    a\n0");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn nested_branch_heads_reach_the_enclosing_join() {
    let decl = "my id v=v\nour f(b:bool)(c:bool)(x:list int)(y:int)=if b: (if c: id x else: id x) else: (if c: id y else: id y)";
    check(
        decl,
        &[("f", "bool -> bool -> list int -> int -> (int | list int)")],
    );
    let source = format!("{decl}\n(f true false [1] 2, f false true [3] 4)");
    assert_eq!(
        compile(&source).run(&mut vec![], 65536).unwrap(),
        ["([1], 4)"]
    );
}
