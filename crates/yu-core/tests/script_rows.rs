#![cfg(feature = "syntax")]
//! Open type inference must work before there is a single runtime call.
use std::{
    io::Write,
    process::{Command, Stdio},
};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::Script};

#[path = "script_rows/annotations.rs"]
mod annotations;
#[path = "script_rows/arithmetic.rs"]
mod arithmetic;
#[path = "script_rows/arm_conditions.rs"]
mod arm_conditions;
#[path = "script_rows/attached.rs"]
mod attached;
#[path = "script_rows/callback_parents.rs"]
mod callback_parents;
#[path = "script_rows/callback_routes.rs"]
mod callback_routes;
#[path = "script_rows/clauses.rs"]
mod clauses;
#[path = "script_rows/command.rs"]
mod command;
#[path = "script_rows/companions.rs"]
mod companions;
#[path = "script_rows/conditions.rs"]
mod conditions;
#[path = "script_rows/console.rs"]
mod console;
#[path = "script_rows/coverage.rs"]
mod coverage;
#[path = "script_rows/defaults.rs"]
mod defaults;
#[path = "script_rows/dependencies.rs"]
mod dependencies;
#[path = "script_rows/each.rs"]
mod each;
#[path = "script_rows/equality_impl.rs"]
mod equality_impl;
#[path = "script_rows/exports.rs"]
mod exports;
#[path = "script_rows/families.rs"]
mod families;
#[path = "script_rows/fields.rs"]
mod fields;
#[path = "script_rows/fold.rs"]
mod fold;
#[path = "script_rows/fresh_callbacks.rs"]
mod fresh_callbacks;
#[path = "script_rows/gathered.rs"]
mod gathered;
#[path = "script_rows/index.rs"]
mod index;
#[path = "script_rows/inherited.rs"]
mod inherited;
#[path = "script_rows/inline_tree.rs"]
mod inline_tree;
#[path = "script_rows/joined_callbacks.rs"]
mod joined_callbacks;
#[path = "script_rows/joined_handlers.rs"]
mod joined_handlers;
#[path = "script_rows/joins.rs"]
mod joins;
#[path = "script_rows/json.rs"]
mod json;
#[path = "script_rows/lexical.rs"]
mod lexical;
#[path = "script_rows/list_equality.rs"]
mod list_equality;
#[path = "script_rows/list_ports.rs"]
mod list_ports;
#[path = "script_rows/lists.rs"]
mod lists;
#[path = "script_rows/local.rs"]
mod local;
#[path = "script_rows/loops.rs"]
mod loops;
#[path = "script_rows/manuscript.rs"]
mod manuscript;
#[path = "script_rows/math.rs"]
mod math;
#[path = "script_rows/method_arguments.rs"]
mod method_arguments;
#[path = "script_rows/method_bodies.rs"]
mod method_bodies;
#[path = "script_rows/modules.rs"]
mod modules;
#[path = "script_rows/multiplicity.rs"]
mod multiplicity;
#[path = "script_rows/nested.rs"]
mod nested;
#[path = "script_rows/once.rs"]
mod once;
#[path = "script_rows/ordered.rs"]
mod ordered;
#[path = "script_rows/payload_callbacks.rs"]
mod payload_callbacks;
#[path = "script_rows/prerequisites.rs"]
mod prerequisites;
#[path = "script_rows/presence.rs"]
mod presence;
#[path = "script_rows/product_defaults.rs"]
mod product_defaults;
#[path = "script_rows/products.rs"]
mod products;
#[path = "script_rows/receiver_outputs.rs"]
mod receiver_outputs;
#[path = "script_rows/recursive_methods.rs"]
mod recursive_methods;
#[path = "script_rows/recursive_tags.rs"]
mod recursive_tags;
#[path = "script_rows/references.rs"]
mod references;
#[path = "script_rows/replay.rs"]
mod replay;
#[path = "script_rows/result_members.rs"]
mod result_members;
#[path = "script_rows/shots.rs"]
mod shots;
#[path = "script_rows/spreads.rs"]
mod spreads;
#[path = "script_rows/stage_choices.rs"]
mod stage_choices;
#[path = "script_rows/stages.rs"]
mod stages;
#[path = "script_rows/state.rs"]
mod state;
#[path = "script_rows/stored.rs"]
mod stored;
#[path = "script_rows/stored_arrows.rs"]
mod stored_arrows;
#[path = "script_rows/stored_lists.rs"]
mod stored_lists;
#[path = "script_rows/structured.rs"]
mod structured;
#[path = "script_rows/symbols.rs"]
mod symbols;
#[path = "script_rows/tagged_callbacks.rs"]
mod tagged_callbacks;
#[path = "script_rows/task.rs"]
mod task;
#[path = "script_rows/type_constructors.rs"]
mod type_constructors;
#[path = "script_rows/where_clauses.rs"]
mod where_clauses;
#[path = "script_rows/with_scope.rs"]
mod with_scope;

fn compile(source: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
}

fn check(source: &str, expected: &[(&str, &str)]) {
    let script = compile(source);
    let schemes: Vec<_> = script
        .schemes()
        .iter()
        .map(|(n, s)| (n.as_str(), s.to_string()))
        .collect();
    let want: Vec<_> = expected.iter().map(|&(n, s)| (n, s.to_owned())).collect();
    assert_eq!(schemes, want, "{source}");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    let want: Vec<_> = expected
        .iter()
        .map(|&(n, s)| (n.to_owned(), Some(s.to_owned())))
        .collect();
    assert_eq!(types, want, "{source}");
}

const APPLY: &str = "('a -> ['e] 'b) -> 'a -> ['e] 'b";
const TWICE: &str = "(('a | 'b) ['e] -> ['e] 'b) -> 'a -> ['e] 'b";
const COMPOSE: &str = "('a ['e] -> ['d] 'b) -> ('c -> ['e] 'a) -> 'c -> ['d, 'e?] 'b";
const STAGED: &str = "('a ['e] -> ['d] 'b) -> ('c ['r] -> ['e[_]] 'a) -> 'c ['r[_]] -> ['d] 'b";
const SOURCE: &str = "our apply f x = f x\nour twice f x = f (f x)";

#[test]
fn open_before_specialization() {
    check(SOURCE, &[("apply", APPLY), ("twice", TWICE)]);
    check(
        "pub once(k,y)=k(y)\nour thrice h z=h(h(h z))",
        &[("once", APPLY), ("thrice", TWICE)],
    );
    let src = format!("{SOURCE}\nmy id x=x\ntwice id 3\napply id true");
    check(&src, &[("apply", APPLY), ("twice", TWICE)]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 20).unwrap(),
        ["3", "true"]
    );
}

const OPS: &str = "act tick:
    our inc: int -> int
act log:
    our echo: str -> str
my number x = tick::inc x
my message x = log::echo x
";

#[test]
fn value_and_latent_parameters_open_together() {
    check(
        &format!(
            "{OPS}my call f x = f x
our one x = call number x
our two x = call message x
our partial x = call x
our combined x = call number (call number x)
our caller f x = f (tick::inc x)
our separate f g x = call f (call g x)"
        ),
        &[
            ("one", "int -> [tick] int"),
            ("two", "str -> [log] str"),
            ("partial", APPLY),
            ("combined", "int -> [tick] int"),
            ("caller", "(int -> ['e] 'a) -> int -> ['e, tick] 'a"),
            (
                "separate",
                "('a -> ['e] 'b) -> ('c -> ['e1] 'a) -> 'c -> ['e, 'e1] 'b",
            ),
        ],
    );
}

#[test]
fn reject_impossible_callback_even_if_never_run() {
    let src = format!("{OPS}my call f x=f x\nour bad x=call number true");
    let e = Prelude::standard()
        .unwrap()
        .compile_script(src.clone().into())
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::InconsistentTypes);
    assert_eq!(&src[e.range], "call number true");
}

#[test]
fn recursive_component_shares_ports_and_generalizes_for_the_next_user() {
    for defs in [
        "my left f x = right f x\nmy right f x = if true: f x else: left f x",
        "my right f x = if true: f x else: left f x\nmy left f x = right f x",
    ] {
        check(
            &format!("{OPS}our a x = right number x\n{defs}\nour b x = left message x"),
            &[("a", "int -> [tick] int"), ("b", "str -> [log] str")],
        );
    }
}

#[test]
fn inspection_uses_the_definition_environment() {
    check(
        "our call f x=f x\nmy call f x=x\nour copy f x=call f x",
        &[("call", APPLY), ("copy", "any -> 'a -> 'a")],
    );
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script("our self_apply x=x x".into())
        .unwrap();
    assert_eq!(types, [("self_apply".to_owned(), None)]);
}

#[test]
fn cli_does_not_run_the_script_when_showing_types() {
    let mut p = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["check", "--types", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(p.stdin.take().unwrap(), "{SOURCE}\nsay 5").unwrap();
    let out = p.wait_with_output().unwrap();
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        format!("apply: {APPLY}\ntwice: {TWICE}\n")
    );
}

#[test]
fn signed_instances_keep_origin_and_strict_computations_separate() {
    use yu_core::effect::{Mark, infer::Row};
    let script = compile(SOURCE);
    let callback: Row = [-7, -1, 0, 1, 17]
        .map(|n| Mark {
            parent: 7,
            op: 2,
            weight: vec![n, 0, -3],
        })
        .into();
    let pure = Row::new();
    let first: Row = [Mark {
        parent: 7,
        op: 2,
        weight: vec![],
    }]
    .into();
    let second: Row = [Mark {
        parent: 7,
        op: 1,
        weight: vec![],
    }]
    .into();
    for (_, scheme) in script.schemes() {
        let rows = std::slice::from_ref(&callback);
        let half = scheme.activate(rows, std::slice::from_ref(&first)).unwrap();
        assert_eq!(half.steps, std::slice::from_ref(&first));
        let full = scheme
            .activate(rows, &[first.clone(), second.clone()])
            .unwrap();
        assert!(full.protected[0].iter().all(|x| x.weight[0] == 1));
        assert_eq!(full.protected[0].len(), 5);
        assert_eq!(full.steps[0], first);
        assert_eq!(full.steps[1], &callback | &second);
        assert_eq!(
            scheme
                .activate(std::slice::from_ref(&pure), &[pure.clone(), pure.clone()])
                .unwrap()
                .steps,
            [pure.clone(), pure.clone()]
        );
        assert!(scheme.activate(&[], &[]).is_none());
        assert!(
            scheme
                .activate(rows, &[pure.clone(), pure.clone(), pure.clone()])
                .is_none()
        );
    }
}

#[test]
fn computed_let_and_alias_capture_one_monomorphic_callback() {
    let src = "my apply f x = f x
our indirect f x = {
    my p = apply f
    my alias = p
    alias (p x)
}
our delayed f x = {
    my y=f x
    f y
}";
    // Unlike f (f x), both reads consume a value computed earlier, or
    // pass it through the strict argument of a partial application.
    let strict = "(('a | 'b) -> ['e] 'b) -> 'a -> ['e] 'b";
    check(src, &[("indirect", strict), ("delayed", strict)]);
    let out = compile(&format!(
        "{src}\nindirect (\\n -> n+1) 40\ndelayed (\\b -> b) true"
    ));
    assert_eq!(out.run(&mut Vec::new(), 64).unwrap(), ["42", "true"]);
}

#[test]
fn substitution_precedes_capture_and_resumption_keeps_the_action_row() {
    let src = "act ask:
    our get: () -> int
    our put: int -> ()
    our stop(x: [ask] _) = catch x:
        get(), k -> 42
        v -> v
act log:
    our mark: int -> int
my handle(a: [ask] _) = catch a:
    ask::get(), k -> 42
    v -> v
my apply f x=f x
my fetch x=ask::get()
our local x = catch ask::get(): ask::get(), k -> 7
our more x = catch ask::get(): ask::get(), k -> k 7
our arm x = catch ask::get(): ask::get(), k -> log::mark 1
our other x = catch ask::put x: ask::get(), k -> ()
our shield f x = handle (f x)
our through x = handle (apply fetch x)
our select x = (apply fetch x).stop
our hidden x = shield fetch x";
    check(
        src,
        &[
            ("local", "any -> int"),
            ("more", "any -> [ask] int"),
            ("arm", "any -> [log] int"),
            ("other", "int -> [ask] ()"),
            ("shield", "('a -> ['e] 'b) -> 'a -> ['e] ('b | int)"),
            ("through", "any -> int"),
            ("select", "any -> int"),
            ("hidden", "any -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&format!("{src}\nselect 1\nthrough 1\nlocal 1"))
            .run(&mut Vec::new(), 64)
            .unwrap(),
        ["42", "42", "7"]
    );
    let e = Prelude::standard()
        .unwrap()
        .compile_script(format!("{src}\nhidden 1").into())
        .err()
        .unwrap();
    assert!(matches!(e.cause, Cause::Unhandled(_)));
}

#[test]
fn method_body_adds_an_edge_before_the_component_generalizes() {
    let declarations = "act p:
    our get: () -> int
    our stop(x: [p] _) = catch x:
        get(), k -> helper 0
        v -> v
act q:
    our echo: int -> int
";
    let a = "our outer x = (p::get()).stop";
    let b = "our helper x = if true: q::echo x else: outer x";
    let first = ("outer", "any -> [q] int");
    let second = ("helper", "int -> [q] int");
    check(&format!("{declarations}{a}\n{b}"), &[first, second]);
    check(&format!("{declarations}{b}\n{a}"), &[second, first]);
    // Neither an assumed target nor an unannotated callback justifies a dot.
    let src = format!("{declarations}our outer f = (f 1).stop\nour helper x = p::get()");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types[0].1, None);
}

#[test]
fn weak_local_shares_one_callback_row_but_a_new_instance_is_independent() {
    let src = "act a:
    our read: int -> int
act b:
    our read: int -> int
my apply f x = f x
my id x = x
my read_a x = a::read x
my read_b x = b::read x
our shared x = {
    my call = id apply
    my alias = call
    my pending = call read_a
    alias read_b x
}
our fresh x = {
    my pending = apply read_a
    apply read_b x
}";
    check(
        src,
        &[("shared", "int -> [a, b] int"), ("fresh", "int -> [b] int")],
    );
}

const REQUESTS: &str = "act ask:
    our get: () -> int
    our post: int -> int
act log:
    our get: () -> int
my inner(x: [ask, log] _) = catch x:
    ask::get(), k -> 10
    log::get(), k -> 11
my complete(x: [ask, log] _) = catch x:
    ask::get(), k -> 10
    ask::post _, k -> 12
    log::get(), k -> 11
my outer(x: [ask, log] _) = catch x:
    ask::get(), k -> 20
    log::get(), k -> 21
my source x = ask::get()
my other x = log::get()
";

#[test]
fn grants_filter_only_permitted_operations_on_every_route() {
    let src = format!(
        "{REQUESTS}my post x = ask::post x
my h (f: _ -> [ask] _) x = catch f x: ask::get(), k -> 10
my all (f: _ -> [_] _) x = inner (f x)
my hide f x = all f x
my resume (f: _ -> [ask] _) x = catch f x: ask::get(), k -> k 1
my branch (f: _ -> [ask] _) x = if true: h f x else: f x
our got x = h source x
our rem x = h other x
our sibling x = h post x
our hidden x = hide source x
our resumed x = resume source x
our bypass x = branch source x
my identity x = x
our pure x = h identity x\n"
    );
    check(
        &src,
        &[
            ("got", "any -> [ask] int"),
            ("rem", "any -> [log] int"),
            ("sibling", "int -> [ask] int"),
            ("hidden", "any -> [ask] int"),
            ("resumed", "any -> [ask] int"),
            ("bypass", "any -> [ask] int"),
            ("pure", "'a -> ('a | int)"),
        ],
    );
    let script = compile(&format!(
        "{src}outer (got 1)\nouter (rem 1)\nouter (all other 1)\nouter (hidden 1)"
    ));
    assert_eq!(
        script.run(&mut Vec::new(), 64).unwrap(),
        ["10", "21", "11", "20"]
    );
}

#[test]
fn signed_activation_keeps_both_outer_signs_and_same_parent_siblings() {
    use yu_core::effect::{Mark, infer::Row};
    let src = format!(
        "{REQUESTS}our read x = source x
our send x = ask::post x
our h (f: _ -> [ask] _) x = catch f x: ask::get(), k -> 10"
    );
    let script = compile(&src);
    let schemes = script.schemes();
    let key = |i: usize| {
        schemes[i]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0)
            .into_iter()
            .next()
            .unwrap()
    };
    let get = key(0);
    let post = key(1);
    let h = &schemes[2].1;
    assert_eq!(
        h.to_string(),
        "('a -> ['e[ask]] 'b) -> 'a -> ['e] ('b | int)"
    );
    let original: Row = [-1, 0, 1]
        .map(|i| Mark {
            weight: vec![i],
            ..get.clone()
        })
        .into_iter()
        .chain([post.clone()])
        .collect();
    let mut expected = original.clone();
    expected.retain(|m| m.op == post.op || m.weight != [0]);
    let active = h.activate(&[original], &[Row::new(), Row::new()]).unwrap();
    assert_eq!(active.steps[1], expected);
    assert!(active.protected[0].iter().all(|m| m.weight[0] == 0));
}

#[test]
fn unannotated_peer_protects_a_glob_input_until_return() {
    let left = "my left (f: _ -> [_] _) x = right f x";
    let right = "my right f x = if true: inner (f x) else: left f x";
    for (a, b) in [(left, right), (right, left)] {
        check(
            &format!("{REQUESTS}{a}\n{b}\nour entry x = left source x"),
            &[("entry", "any -> [ask] int")],
        );
    }
}

#[test]
fn check_return_rows_once_before_generalization() {
    for body in [
        "our bad x: [ask] int = log::get()",
        "our bad (f: int -> [log] int): [ask] int = f 1",
        "our a x: [ask] int = b x\nmy b x = if true: log::get() else: a x",
        "my b x = if true: log::get() else: a x\nour a x: [ask] int = b x",
    ] {
        let src = format!("{REQUESTS}{body}");
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.clone().into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
        assert_eq!(&src[err.range], "[ask]");
    }
    let src = format!(
        "{REQUESTS}my open f: [] _ = f 1
my typed (f: int -> [ask] int): [ask] int = f 1
my unit x: [] () = ()
our run x = open source
outer (run 1)
outer (typed source)
unit 1"
    );
    check(&src, &[("run", "any -> [ask] int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["20", "20", "()"]
    );
}

#[test]
fn protected_and_released_paths_share_a_covariant_upper_bound() {
    for branches in ["f else: call f", "call f else: f"] {
        check(
            &format!(
                "my call f x = f x
our joined (f: _ -> _) = if true: {branches}
our again f = joined f
our activated f = call f"
            ),
            &[
                ("joined", "('a -> ['e] 'b) -> 'a -> ['e] 'b"),
                ("again", "('a -> ['e] 'b) -> 'a -> ['e] 'b"),
                ("activated", APPLY),
            ],
        );
    }
}

#[test]
fn compose_preserves_the_origin_through_a_second_instantiation() {
    let src = format!(
        "{REQUESTS}our compose f g x = f (g x)
our visible f (g: _ -> [_] _) x = f (g x)
my again f g x = visible f g x
my pass f (g: _ -> [ask] _) x = visible f g x
my post x = ask::post x
our hidden x = compose inner source x
our captured x = visible inner source x
our indirectly x = again inner source x
our exposed x = pass inner source x
our denied x = pass inner other x
our sibling x = visible inner post x
outer (hidden 1)
outer (captured 1)
outer (indirectly 1)
outer (exposed 1)
outer (denied 1)"
    );
    check(
        &src,
        &[
            ("compose", COMPOSE),
            (
                "visible",
                "('a ['e] -> ['d] 'b) -> ('c -> ['e[_]] 'a) -> 'c -> ['d] 'b",
            ),
            ("hidden", "any -> [ask] int"),
            ("captured", "any -> [ask] int"),
            ("indirectly", "any -> [ask] int"),
            ("exposed", "any -> [ask] int"),
            ("denied", "any -> [log] int"),
            ("sibling", "int -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["20", "10", "20", "10", "21"]
    );
}

#[test]
fn only_an_indirect_protected_origin_needs_a_release_marker() {
    check(
        &format!(
            "{REQUESTS}our named f (g: _ -> [ask] _) x = f (g x)
our bypass f g x = if true: f (g x) else: g x
our compose(f, g: _ -> [_] _, x: [_] _) = f g(x)
our relay f (g: _ -> [_] _) (x: [_] _) = compose f g x
our pipes f (g: _ -> [_] _) (x: [_] _) = x | g | f"
        ),
        &[
            (
                "named",
                "('a ['e] -> ['d] 'b) -> ('c -> ['e[ask]] 'a) -> 'c -> ['d, 'e?] 'b",
            ),
            (
                "bypass",
                "('a ['e] -> ['d] 'b) -> ('c -> ['e] 'a) -> 'c -> ['d, 'e] ('a | 'b)",
            ),
            ("compose", STAGED),
            ("relay", STAGED),
            ("pipes", STAGED),
        ],
    );
}

#[test]
fn an_explicit_computation_is_run_inside_both_consumers() {
    let src = format!(
        "{REQUESTS}my compose(f, g: _ -> [_] _, x: [_] _) = f g(x)
my relay f (g: _ -> [_] _) (x: [_] _) = compose f g x
my restrict(f, g: _ -> [_] _, x: [ask] _) = f g(x)
my delayed (x: [_] _) k = k x
my id x = x
our at_g() = compose(id, inner, ask::get())
our at_f() = compose inner id (ask::get())
our outside() = compose(id, id, ask::get())
our reopened() = relay(id, inner, ask::get())
our masked() = restrict id inner (log::get())
our partial() = delayed (ask::get()) inner
our piped() = ask::get() | compose id inner
outer (at_g())
outer (at_f())
outer (outside())
outer (reopened())
outer (masked())
outer (partial())
outer (piped())"
    );
    check(
        &src,
        &[
            ("at_g", "() -> int"),
            ("at_f", "() -> int"),
            ("outside", "() -> [ask] int"),
            ("reopened", "() -> int"),
            ("masked", "() -> [log] int"),
            ("partial", "() -> int"),
            ("piped", "() -> int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["10", "10", "20", "10", "21", "10", "10"]
    );
}

#[test]
fn returning_a_partial_application_preserves_the_remaining_computation_parameter() {
    let src = format!(
        "{REQUESTS}my compose(f, g: _ -> [_] _, x: [_] _) = f g(x)
our part f (g: _ -> [_] _) = compose f g
my id x = x
my stop (x: [ask] _) = inner x
our captured() = part id inner (ask::get())
our escaped() = part id id (ask::get())
our ordinary() = part id stop (ask::get())
our protected() = part stop id (log::get())
outer (captured())
outer (escaped())
outer (ordinary())
outer (protected())"
    );
    check(
        &src,
        &[
            ("part", STAGED),
            ("captured", "() -> int"),
            ("escaped", "() -> [ask] int"),
            ("ordinary", "() -> int"),
            ("protected", "() -> [log] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["10", "20", "10", "21"]
    );
}

#[test]
fn mutual_recursion_forwards_the_same_suspended_argument_across_a_back_edge() {
    let src = format!(
        "{REQUESTS}our left(f, g: _ -> [_] _, x: [_] _, ready) =
    if ready: f g(x) else: right(f, g, x, true)
our right(f, g: _ -> [_] _, x: [_] _, ready) = left(f, g, x, ready)
my id x = x
our caught() = right(id, inner, ask::get(), false)
our forwarded() = left(id, id, ask::get(), false)
outer (caught())
outer (forwarded())"
    );
    let signature =
        "('a ['e] -> ['d] 'b) -> ('c ['r] -> ['e[_]] 'a) -> 'c ['r[_]] -> bool -> ['d] 'b";
    check(
        &src,
        &[
            ("left", signature),
            ("right", signature),
            ("caught", "() -> int"),
            ("forwarded", "() -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["10", "20"]
    );
}

#[test]
fn a_handler_argument_has_separate_permissions_for_its_action_and_arms() {
    let src = format!(
        "{REQUESTS}my hidden(f, g, x: [_] _) = f g(x)
my allowed(f, g: _ -> [log] _, x: [_] _) = f g(x)
my bounce(x: [ask] _) = catch x: ask::get(), k -> log::get()
my resume(x: [ask] _) = catch x: ask::get(), k -> k 1
my id x = x
our a() = hidden(inner, bounce, ask::get())
our b() = allowed(inner, bounce, ask::get())
outer (a())
outer (b())
outer (allowed id resume (ask::get() + ask::get()))"
    );
    check(&src, &[("a", "() -> [log] int"), ("b", "() -> int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["21", "11", "20"]
    );
}

#[test]
fn staged_activation_keeps_the_two_consumers_even_when_their_inputs_are_implicit_in_the_result() {
    use yu_core::effect::{Mark, infer::Row};
    let src = compile("our compose(f, g: _ -> [_] _, x: [_] _) = f g(x)");
    let scheme = &src.schemes()[0].1;
    let mark = |op, w| Mark {
        parent: 7,
        op,
        weight: vec![w],
    };
    let own = mark(0, 0);
    let middle = mark(1, 0);
    let input = mark(2, 0);
    let prior = mark(2, -1);
    let callbacks = [Row::from([own.clone()]), Row::from([middle.clone()])];
    let args = [
        Row::new(),
        Row::new(),
        Row::from([input.clone(), prior.clone()]),
    ];
    let run = |consumer| {
        scheme
            .activate_with(&callbacks, &args, |i, m| {
                assert_ne!(m.op, 0);
                assert!(m.op == 2 || i == 0);
                assert_eq!(m.weight, [0, 0]);
                i != consumer
            })
            .unwrap()
            .steps
            .pop()
            .unwrap()
    };
    assert_eq!(run(0), Row::from([own.clone(), prior.clone()]));
    assert_eq!(
        run(1),
        Row::from([own.clone(), middle.clone(), prior.clone()])
    );
    assert_eq!(run(2), Row::from([own, middle, input, prior]));
}

#[test]
fn subtracting_an_argument_never_subtracts_the_consumers_own_requests() {
    let src = format!(
        "{REQUESTS}my visible f (g: _ -> [ask] _) x = f (g x)
my emit(x: [ask] _) = catch x: ask::get(), k -> ask::get()
my resume(x: [ask] _) = catch x: ask::get(), k -> k 1
my pure x = 1
our own x = visible emit source x
our shallow x = visible resume source x
our empty x = visible inner pure x
outer (own 1)
outer (shallow 1)
outer (empty 1)"
    );
    check(
        &src,
        &[
            ("own", "any -> [ask] int"),
            ("shallow", "any -> [ask] int"),
            ("empty", "any -> int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["20", "1", "1"]
    );
}

#[test]
fn release_applies_to_the_forwarded_occurrences_only() {
    use yu_core::effect::{Mark, infer::Row};
    let src = "our hidden f g x = f (g x)\nour open f (g: _ -> [_] _) x = f (g x)";
    let s = compile(src);
    let hidden = &s.schemes()[0].1;
    let exposed = &s.schemes()[1].1;
    let get = Mark {
        parent: 7,
        op: 1,
        weight: vec![0],
    };
    let mut prior = get.clone();
    prior.weight[0] = -1;
    let inputs: Row = [get.clone(), prior.clone()].into();
    let args = [Row::new(), Row::new(), Row::new()];
    let instance = |consumer: Row| [consumer, inputs.clone()];
    let ordinary = exposed.activate(&instance(Row::new()), &args).unwrap();
    assert_eq!(ordinary.steps[2], inputs);
    let stop = |i: usize, m: &Mark| {
        assert_eq!(i, 0);
        assert_eq!((m.parent, m.op), (7, 1));
        false
    };
    let filtered = exposed
        .activate_with(&instance(Row::new()), &args, stop)
        .unwrap();
    assert_eq!(filtered.steps[2], Row::from([prior]));
    let own = exposed
        .activate_with(&instance(Row::from([get])), &args, stop)
        .unwrap();
    assert_eq!(own.steps[2], inputs);
    let protected = hidden
        .activate_with(&instance(Row::new()), &args, |_, _| panic!("protected"))
        .unwrap();
    assert_eq!(protected.steps[2], inputs);
}

#[test]
fn named_permissions_supply_method_evidence_and_glob_permits_an_explicit_arm() {
    let src = "act p:
    our get: () -> int
    our stop(x: [p] _) = catch x:
        get(), k -> 42
        v -> v
my src x = p::get()
our typed (f: _ -> [p] int) x = (f x).stop
our test x=typed src x
our open (f: _ -> [p] _) x = (f x).stop
our test2 x=open src x
test 1
test2 1";
    let script = compile(src);
    assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), ["42", "42"]);
    let exports = script.schemes();
    assert_eq!(exports.len(), 4);
    for (name, ty) in exports {
        if name.starts_with("test") {
            assert_eq!(ty.to_string(), "any -> int");
        }
    }
    let src = format!(
        "{REQUESTS}my explicit (f: _ -> [_] _) x = catch f x: ask::get(), k -> 1
our test x = explicit source x"
    );
    check(&src, &[("test", "any -> [ask] int")]);
}

#[test]
fn a_bypass_restores_the_argument_but_two_nested_handlers_do_not() {
    let src = format!(
        "{REQUESTS}my id x=x
my visible f (g: _ -> [_] _) x = f (g x)
my joint f (g: _ -> [_] _) x = if true: f (g x) else: g x
my traced f (g: _ -> [_] _) x = f (f (g x))
our restored x = joint complete source x
our nested x = traced complete source x
our standard x = visible id source x"
    );
    check(
        &src,
        &[
            ("restored", "any -> [ask] int"),
            ("nested", "any -> int"),
            ("standard", "any -> [ask] int"),
        ],
    );
}

#[test]
fn a_pending_method_is_not_a_pure_argument() {
    check(
        "act p:
    our get: () -> int
    our stop(x: [p] _) = catch x:
        get(), k -> q::echo 1
        v -> v
act q:
    our echo: int -> int
my id x = x
our pending x = id ((p::get()).stop)
our early x = id (q::echo 2)",
        &[("pending", "any -> [q] int"), ("early", "any -> [q] int")],
    );
}

#[test]
fn catching_an_application_preserves_hidden_requests_but_a_direct_arm_needs_permission() {
    let defs = format!(
        "{REQUESTS}my thunk () = ask::get()
my hidden f = catch f(): ask::get(), k -> 1
my denied (f: () -> [log] int) = catch f(): ask::get(), k -> 1
my granted (f: () -> [ask] int) = catch f(): ask::get(), k -> 1
our private x = hidden thunk
our log_only x = denied thunk
our public x = granted thunk"
    );
    check(
        &defs,
        &[
            ("private", "any -> [ask] int"),
            ("log_only", "any -> [ask] int"),
            ("public", "any -> [ask] int"),
        ],
    );
    let src = format!("{defs}\nouter (private 1)\nouter (log_only 1)\nouter (public 1)");
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["20", "20", "1"]
    );
    let invalid = format!("{REQUESTS}my direct (a: [log] _) = catch a: ask::get(), k -> 1");
    let e = Prelude::standard()
        .unwrap()
        .compile_script(invalid.into())
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::InvalidHandler);
}
