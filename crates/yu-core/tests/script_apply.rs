#![cfg(feature = "syntax")]
//! §3.3. Currying, written argument order and protected callbacks.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut out = Vec::new();
    let roots = code.run(&mut out, 32).unwrap();
    (roots, String::from_utf8(out).unwrap())
}

#[test]
fn local_functions_keep_definition_values_and_reference_identity() {
    for src in [
        r#"my go x =
    my step a b = x+a+b
    my f = step 3
    my x = 100
    f 4
go 2"#,
        r#"my run () =
    my $n = 4
    my set x = &n = x
    set 9
    $n
run()"#,
    ] {
        assert_eq!(run(src).0, ["9"]);
    }
}

#[test]
fn branches_and_reused_partials_keep_their_own_lexical_bindings() {
    let src = r#"my compute x =
    my add = \a b -> x + a + b
    my plus = add 2
    my choose flag =
        if flag:
            my x = 100
            plus x
        else:
            my x = 200
            plus x
    my x = 300
    (choose true, choose false, plus x, add 3 4)
compute 1
compute 10"#;
    assert_eq!(run(src).0, ["(103, 203, 303, 8)", "(112, 212, 312, 17)"]);
}

#[test]
fn higher_order_example_and_reusable_partial_calls() {
    let source = include_str!("../../../examples/effect-hygiene/01_higher_order_inference.yu");
    assert_eq!(run(source).1, "22\n");
    let source = r#"my twice f x = f (f x)
my add x y = x + y
my inc = add 1
twice inc 20
twice(add(2),3)
twice(inc)(4)
(add 3) 4
add 4: 8"#;
    assert_eq!(run(source).0, ["22", "7", "6", "7", "12"]);
}

#[test]
fn shared_application_syntax_keeps_local_callees_and_replays_effects() {
    let src = r#"my twice ref x = ref (ref x)
my next_value x = {say x; x + 1}
my twice_value x = x * 2
twice next_value 3
twice twice_value 3
twice next_value 7"#;
    let (roots, output) = run(src);
    assert_eq!(roots, ["5", "12", "9"]);
    assert_eq!(output, "3\n4\n7\n8\n");
}

#[test]
fn optional_head_only_in_c_calls() {
    let f = "my f {x = 0} y = x + y\n";
    let src = format!(
        "{f}f(2)
f(x=1,2)
f(2,x=3)
my g = f(x=9)
g 1
my r = {{x: 10,}}
my h = f(r)
h(1)
my x = 7
f({{x,}},5)
f({{}},6)"
    );
    assert_eq!(run(&src).0, ["2", "3", "5", "10", "11", "12", "6"]);
    for bad in ["f 2", "f()", "my r = {x: true,}\nf(r,1)", "f(1,x=true)"] {
        let err = compile(&format!("{f}{bad}")).err().unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes, "{bad}");
    }
    assert!(compile("my f {x} y = x+y\nf(2)").is_err());
    assert_eq!(run("my hello () = 7\nhello()").0, ["7"]);
}

#[test]
fn an_empty_c_call_supplies_one_unit_after_the_same_defaults_as_explicit_unit() {
    let src = r#"my f {x = {say "default"; 3}} () = x
my g = f(x=9)
my from_default () = f()
my from_unit () = f(())
from_default()
from_unit()
f()
f(())
f(x=4, ())
g()
g(())"#;
    let (roots, out) = run(src);
    assert_eq!(roots, ["3", "3", "3", "3", "4", "9", "9"]);
    assert_eq!(out, "default\ndefault\ndefault\ndefault\n");
    for f in [
        "my f = \\{x = 4} () -> x",
        "my f {x = 4} (a:[] ()) = { a; x }",
        "my id x = x\nmy a {x = 4} () = x\nmy f = id a",
    ] {
        assert_eq!(run(&format!("{f}\nf()\nf(())")).0, ["4", "4"]);
    }
    for bad in ["f ()", "f((), ())", "f({x: true,}, ())"] {
        assert!(
            compile(&format!("my f {{x = 3}} () = x+1\n{bad}")).is_err(),
            "{bad}"
        );
    }
    for call in ["f()", "f(())"] {
        assert!(compile(&format!("my f {{x}} () = x\n{call}")).is_err());
    }
}

#[test]
fn a_returned_function_can_perform_before_the_next_positional_argument() {
    let src = r#"my h x={say x; \y -> y}
h(1,({say 2;3}))
h 4 ({say 5;6})"#;
    let (roots, out) = run(src);
    assert_eq!(roots, ["3", "6"]);
    assert_eq!(out, "1\n2\n4\n5\n");
}

#[test]
fn evaluate_written_arguments_then_pack_without_replaying_any_expression() {
    let src = r#"my f {x=1, y=2} z = x+y+z
f(({say 1; 3}), y=({say 2; 3}), x=({say 3; 4}))
f(x=({say 4; 5}), 3, x=({say 5; 6}))"#;
    let (roots, out) = run(src);
    assert_eq!(roots, ["10", "10"]);
    assert_eq!(out, "1\n2\n3\n4\n5\n");
    // State assignment remains a positional expression.
    assert_eq!(run("my f x y = y\nmy $n=1\nf(&n = 4,$n)").0, ["4"]);
}

#[test]
fn named_record_and_omitted_arguments_read_the_current_local() {
    let src = r#"my x = 90
my combine {x = 10} y = x + y
my go x = (combine(x=x,1), combine({x:x},2), combine(x+3), x)
go 4
go 8
x"#;
    assert_eq!(run(src).0, ["(5, 6, 17, 4)", "(9, 10, 21, 8)", "90"]);
}

#[test]
fn partial_application_runs_defaults_at_the_record_argument_once() {
    let src = r#"my f {x = ({say 1; 2}), y = x+1} z = y+z
my g = f {}
say 9
g 2
g 5
f(({say 3; 2}))
f(x=4,5)"#;
    let explicit = src.replace("f(({say 3; 2}))", "f({}, ({say 3; 2}))");
    let (roots, out) = run(&explicit);
    assert_eq!(roots, ["()", "5", "8", "5", "10"]);
    assert_eq!(out, "1\n9\n1\n3\n");
    assert_eq!(run(src), (roots, out));
}

#[test]
fn partial_callbacks_keep_the_first_argument_boundary_across_forwarding() {
    let src = r#"my pick x y = return (x+y)
my run f = sub: { f 2; 0 }
my relay f = sub: { run f; 0 }
sub: { my g = pick 10; my n = relay g; 99 }"#;
    assert_eq!(run(src).0, ["12"]);
}

#[test]
fn curried_methods_retain_the_receiver_and_bound_values() {
    let src = r#"struct point { x:int } with:
    our p.add a b = p.x+a+b
my p = point {x:5,}
my $n = 1
my g = p.add $n
&n = 9
g 2
p.add(1,2)"#;
    assert_eq!(run(src).0, ["()", "8", "8"]);
    let err = compile("my add (x: int) y=x+y\nmy g = add true\n0")
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

const ASK: &str = "act ask:
    our get: () -> int
my read ()=ask::get()
my id x=x
";

#[test]
fn an_old_callee_and_a_new_argument_see_different_handlers() {
    for (invoke, result) in [
        ("f=ask::get()", "3"),
        ("f=catch f (): ask::get(), k -> k 1", "2"),
        ("(f:_ -> [ask] _)=catch f (): ask::get(), k -> k 1", "1"),
    ] {
        let src = format!(
            "{ASK}my invoke {invoke}
our relay use_f=catch use_f read: ask::get(), k -> k 2
catch relay invoke: ask::get(), k -> k 3"
        );
        assert_eq!(run(&src).0, [result]);
    }
}

#[test]
fn returning_a_callback_undoes_only_the_matching_boundary() {
    for (binding, call) in [("read", "p"), ("id", "p read"), ("id", "(p {f:read,}).f")] {
        let src = format!(
            "{ASK}my p=id {binding}
our use_it ()={call} ()
catch use_it (): ask::get(), k -> k 2"
        );
        assert_eq!(run(&src).0, ["2"]);
    }
    for call in ["(id f)", "(id {a:f,}).a"] {
        let src = format!(
            "{ASK}my run f=catch {call} (): ask::get(), k -> k 1
catch run read: ask::get(), k -> k 2"
        );
        assert_eq!(run(&src).0, ["2"]);
    }
}

#[test]
fn lambda_patterns_consume_one_argument_each_in_source_order() {
    let source = r#"our curry base = \x () (a,b) {y} z -> (base,x,a,b,y,z)
my p = curry 1 2 ()
my q = p (3,4) {y:5,}
q 6
q 7"#;
    assert_eq!(run(source).0, ["(1, 2, 3, 4, 5, 6)", "(1, 2, 3, 4, 5, 7)"]);
    assert_eq!(run(r#"(\_ () _ -> 42) 1 () true"#).0, ["42"]);
    for src in [r#"my f = \() x (x,y) -> y"#, r#"my f = \{x} i x -> i"#] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::Duplicate("x".into())
        );
    }
    assert_eq!(
        compile(r#"(\() y -> y) 2 true"#).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn lambda_defaults_capture_earlier_names_and_run_once_at_the_record_stage() {
    let source = r#"my go a =
    my secret = a + 10
    my f () = \x () {y=x,z=secret} -> y + z
    f () 5 () {}
go 9"#;
    assert_eq!(run(source).0, ["24"]);
    let source = r#"my f = \{x = ({say 1; 2}), y = x+1} z -> y+z
my g = f {}
g 1
g 2
f(3)
f(x=9,1)"#;
    let (roots, stdout) = run(source);
    assert_eq!(roots, ["4", "5", "6", "11"]);
    assert_eq!(stdout, "1\n1\n");
}

#[test]
fn mixed_lambda_headers_keep_computations_and_effects_on_their_own_arrows() {
    let src = r#"act ask:
    our get: () -> int
our curry a = \() i -> (a, i, ask::get())
our defaulted a = \x {y = ask::get()} () z -> (a,x,y,z)
our typed a = \(x: int) () i -> (a,x,i)
my p = curry 1 ()
catch p true: ask::get(), k -> k 3"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            (
                "curry".into(),
                Some("'a -> () -> 'b -> [ask] ('a, 'b, int)".into())
            ),
            (
                "defaulted".into(),
                Some("'a -> 'b -> {y?: 'c} -> [ask] () -> 'd -> ('a, 'b, ('c | int), 'd)".into())
            ),
            (
                "typed".into(),
                Some("'a -> int -> () -> 'b -> ('a, int, 'b)".into())
            ),
        ]
    );
    assert_eq!(script.run(&mut Vec::new(), 32).unwrap(), ["(1, true, 3)"]);
    let src = r#"my f = \x (arg: [_] _) () y -> {arg; (x,y)}
my g = f 1 (say 2)
say 3
g () true"#;
    let (roots, stdout) = run(src);
    assert_eq!(roots, ["()", "(1, true)"]);
    assert_eq!(stdout, "3\n2\n");
}

#[test]
fn fold_step_can_bind_a_unit_accumulator_before_the_element() {
    let src = r#"use std::prelude::*
{
    my $total = 0
    (1..64).fold (): \() i ->
        &total = $total + i
    $total
}"#;
    assert_eq!(run(src).0, ["2080"]);
}

#[test]
fn a_colon_after_arguments_keeps_the_enclosing_argument_a_statement_block() {
    // Like \drawing(..., { ... }) in a manuscript. All the outer
    // statements end in a colon application, but "scope pen(1)" is
    // not a record field. Preserve handler boundaries and draw order.
    let src = r#"act canvas:
    our put: str -> ()

my collect(body: [canvas] ()) = catch body:
    canvas::put item, k -> [item] + collect(k())
    () -> []
my drawing(width: int, height: int, body: [canvas] ()) = collect body
my draw item = canvas::put item
my scope(tag: str, body: [canvas] ()) =
    my items = collect body
    draw(tag + items.join(","))
my pen n = n.show
my line n = "L" + n.show
drawing(24, 12, {
    scope pen(1):
        scope pen(2):
            draw:line 3
            draw:line 4
    draw:line 5
})"#;
    assert_eq!(run(src).0, [r#"["12L3,L4", "L5"]"#]);
}

#[test]
fn a_long_call_keeps_the_scope_of_its_with_tail_on_every_use() {
    let src = r#"my pack a b c d = (d,c,b,a)
my plain x = pack x 2 3 4
my scoped x = pack x 2 3 4 with:
    my x = 5
    pub pack a b c d = (x,a,b,c,d)
plain 1
scoped 7
scoped 9
plain 8"#;
    assert_eq!(
        run(src).0,
        [
            "(4, 3, 2, 1)",
            "(5, 7, 2, 3, 4)",
            "(5, 9, 2, 3, 4)",
            "(4, 3, 2, 8)"
        ]
    );
}
