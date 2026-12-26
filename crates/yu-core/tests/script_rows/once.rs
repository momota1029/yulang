//! §4.5, §5.5–8. Keep the visible action and the saved raw resumption
//! correlated through the local function, the queue and the case arms.
use super::*;
use yu_core::effect::infer::Row;

const FIRST: &str = "'a [nondet, 'r] -> ['r] opt 'a";
const FRONT: &str = "'a [nondet, 'r] -> ['r] opt 'b where 'a: Fold(item = 'b)";

const DISPATCH: &str = r#"act task:
    our signal: bool -> bool
    our finish: () -> never
our run (start:[task] _) = dispatch(start, []) with:
    our dispatch(action:[task] _, queue) = catch action:
        task::signal fork, k -> case queue:
            [] -> if fork: dispatch(k true, queue + [k]) else: dispatch(k false, queue)
            [job, ..rest] -> if fork: dispatch(k true, queue + [k]) else: dispatch(job false, rest + [k])
        task::finish (), _ -> case queue:
            [] -> ()
            [job, ..rest] -> dispatch(job false, rest)
        v -> v"#;

#[test]
fn resuming_a_saved_task_can_requeue_the_current_continuation() {
    let source = r#"my go label =
    say label
    task::signal false
    say label
    task::finish ()
run:
    if task::signal true:
        if task::signal true: go "X"
        else: go "Z"
    else: go "Y""#;
    let mut out = Vec::new();
    compile(&format!("{DISPATCH}\n{source}"))
        .run(&mut out, 256)
        .unwrap();
    assert_eq!(out, b"X\nY\nZ\nX\nY\nZ\n");
    rejects(&DISPATCH.replace("rest + [k]", "rest + [false]"));
}

#[test]
fn an_empty_queue_retains_the_continuation_and_its_output() {
    let source = r#"run:
    if task::signal false: say "unexpected"
    else: say "alone"
    task::finish ()"#;
    let mut out = Vec::new();
    compile(&format!("{DISPATCH}\n{source}"))
        .run(&mut out, 256)
        .unwrap();
    assert_eq!(out, b"alone\n");
}

#[test]
fn all_three_names_preserve_the_action_row_before_any_call() {
    check(
        "our qualified (x:[nondet] _) = nondet::once x
our method (x:[nondet] _) = x.once
our imported (x:[nondet] _) = once x
our via xs = (each xs).once
our front (xs:[nondet] _) = (each xs).once",
        &[
            ("qualified", FIRST),
            ("method", FIRST),
            ("imported", FIRST),
            ("via", "'a -> opt 'b where 'a: Fold(item = 'b)"),
            ("front", FRONT),
        ],
    );
}

#[test]
fn opening_two_copies_keeps_their_payloads_and_foreign_marks_separate() {
    let src = "our f (xs:[nondet] _) = (each xs).once
our res () = f (if nondet::branch(): [1,2] else: [2,3])
our pair () = (f [1,2], f [true,false])
res()
pair()
our fail () = f []
our nested () = once (once true)
fail()
nested()";
    check(
        src,
        &[
            ("f", FRONT),
            ("res", "() -> opt int"),
            ("pair", "() -> (opt int, opt bool)"),
            ("fail", "() -> opt never"),
            ("nested", "() -> opt (opt bool)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [
            "opt::just 1",
            "(opt::just 1, opt::just true)",
            "opt::nil",
            "opt::just(opt::just true)"
        ]
    );
}

#[test]
fn reentering_on_failure_never_consumes_a_protected_or_foreign_mark() {
    let src = "act other:
    our get: () -> int
our via f = once (f())
our inside (f: () -> [nondet] _) = once (f())
our choose () = nondet::branch()
our a () = via choose
our b () = inside choose
our fail () = nondet::reject()
our get () = other::get()
our first (x:[nondet] _) = x.once
catch a(): nondet::branch(), k -> k false
b()";
    check(
        src,
        &[
            ("via", "(() -> ['e] 'a) -> ['e] opt 'a"),
            ("inside", "(() -> ['e[nondet]] 'a) -> ['e] opt 'a"),
            ("choose", "() -> [nondet] bool"),
            ("a", "() -> [nondet] opt bool"),
            ("b", "() -> opt bool"),
            ("fail", "() -> [nondet] never"),
            ("get", "() -> [other] int"),
            ("first", FIRST),
        ],
    );
    let script = compile(src);
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["opt::just false", "opt::just true"]
    );
    let schemes = script.schemes();
    let marks = |i: usize| {
        schemes[i]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0)
    };
    let mut input = marks(2);
    input.extend(marks(5));
    let mut residual = marks(6);
    for mut mark in input.clone() {
        mark.weight = vec![-1, 1];
        residual.insert(mark);
    }
    input.extend(residual.clone());
    for (i, expect) in [(0, &input), (1, &residual)] {
        let activation = schemes[i]
            .1
            .activate(std::slice::from_ref(&input), &[Row::new()])
            .unwrap();
        assert_eq!(&activation.steps[0], expect);
    }
    assert_eq!(
        schemes[7].1.activate(&[], &[input]).unwrap().steps,
        [residual]
    );
}

#[test]
fn generic_enum_positional_payload_keeps_its_parameter() {
    let grouped = r#"pub enum item 'a = vacant | wrap ('a)
pub struct holder {choice:item int}
pub make(n:int) = holder {choice:item::wrap n}
pub get(h:holder) = case h.choice:
    item::wrap n -> n
    item::vacant -> 0
pub text() = case item::wrap "kept":
    item::wrap s -> s
    item::vacant -> ""
(get (make 42), text())"#;
    let bare = grouped.replace("wrap ('a)", "wrap 'a");
    for source in [grouped, &bare] {
        check(
            source,
            &[
                ("make", "int -> holder"),
                ("get", "holder -> int"),
                ("text", "() -> str"),
            ],
        );
        assert_eq!(
            compile(source).run(&mut Vec::new(), 128).unwrap(),
            [r#"(42, "kept")"#],
        );
    }

    // A tuple inside one field is a separate payload. Unknown type
    // parameters must still point at the original token.
    let prelude = Prelude::standard().unwrap();
    let unknown = prelude
        .compile_script("enum item 'a = wrap ('b)".into())
        .err()
        .unwrap();
    assert_eq!(unknown.cause, Cause::Unknown("'b".into()));
    assert_eq!(unknown.range, 21..23);
    assert!(
        prelude
            .compile_script("enum item 'a = wrap (('a,))".into())
            .is_err()
    );
}

#[test]
fn a_constructor_shares_parameters_across_curried_positions_and_labels() {
    let source = r#"enum item 'a = wrap ('a, 'a)
our make x y = item::wrap x y
our left (v:item int) =
    case v:
        item::wrap x y -> x
my ctor = item::wrap
my g = ctor 7
left (g 11)
left (make 42 9)
left (item::wrap(3,4))"#;
    check(
        source,
        &[
            ("make", "'a -> 'b -> item ('a | 'b)"),
            ("left", "item int -> int"),
        ],
    );
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        ["7", "42", "3"]
    );
    let named = "enum item 'a = wrap {value:'a}
my f = item::wrap
our first (x:item int) =
    case x:
        item::wrap {value:v} -> v
first (f {value:42})";
    check(named, &[("first", "item int -> int")]);
    assert_eq!(compile(named).run(&mut Vec::new(), 128).unwrap(), ["42"]);
    let two = r#"enum entry 'a 'b = pair {value:'b,key:'a}
our value (x:entry int str) =
    case x:
        entry::pair {key:k,value:v} -> v
value (entry::pair {key:1,value:"left"})"#;
    check(two, &[("value", "entry int str -> str")]);
    assert_eq!(
        compile(two).run(&mut Vec::new(), 128).unwrap(),
        [r#""left""#]
    );
    let prelude = Prelude::standard().unwrap();
    for bad in [
        two.replace("key:1", "key:false"),
        source.replace("g 11", "g \"bad\""),
        source.replace("make 42", "make false"),
        named.replace("value:42", "value:\"a\""),
        named.replace("value:42", "other:42"),
        "enum item 'a = wrap ('a,int)\nmy f = item::wrap true\nmy bad = f false".to_owned(),
        "enum item 'a = wrap ('a,'a)\nour unused (n:int):item int = item::wrap n \"bad\""
            .to_owned(),
    ] {
        let issue = prelude
            .compile_script(bad.clone().into())
            .err()
            .unwrap_or_else(|| panic!("{bad}"));
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{bad}");
    }
}

const CUSTOM: &str = "enum maybe 'a = gone | present 'a
act decide:
    our fork: () -> bool
    our fail: () -> never
our first(x: [decide] _) = explore(x, []) with:
    our explore(job: [decide] _, pending) = catch job:
        decide::fork(), step -> explore(step false, pending + [step])
        decide::fail(), _ -> case pending:
            [] -> maybe::gone
            [go, ..others] -> explore(go true, others)
        v -> maybe::present v";

#[test]
fn a_local_function_can_save_the_other_shot_and_return_a_different_enum() {
    let src = format!(
        "{CUSTOM}
our useIt () = first (if decide::fork(): 1 else: 2)
our back () = first (if decide::fork(): 3 else: decide::fail())
useIt()
back()"
    );
    check(
        &src,
        &[
            ("first", "'a [decide, 'r] -> ['r] maybe 'a"),
            ("useIt", "() -> maybe int"),
            ("back", "() -> maybe int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["maybe::present 2", "maybe::present 3"]
    );
    for bad in [
        CUSTOM.replace("[step]", "[13]"),
        CUSTOM.replace("go true", "go 0"),
        CUSTOM.replace("step false", "step 42"),
    ] {
        rejects(&bad);
    }
}

#[test]
fn both_case_arms_contribute_values_and_effects_even_before_specialization() {
    let src = "act ask:
    our get: () -> int
our fallback (x:[nondet] _) = case x.once: nil -> ask::get(), just v -> v
our route () = fallback (if nondet::branch(): false else: true)
our fail () = fallback (nondet::reject())
catch fail(): ask::get(), k -> k 7";
    check(
        src,
        &[
            ("fallback", "'a [nondet, 'r] -> ['r, ask] ('a | int)"),
            ("route", "() -> [ask] int | bool"),
            ("fail", "() -> [ask] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["7"]);
    let src = "our default o y = case o: nil -> y, just x -> x
our f xs = default ((each xs).once) 7
f [2,3]
f []";
    check(
        src,
        &[
            ("default", "opt 'a -> 'b -> ('b | 'a)"),
            ("f", "'a -> ('b | int) where 'a: Fold(item = 'b)"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["2", "7"]);
}

#[test]
fn nominal_producers_and_consumers_agree_on_both_compilation_paths() {
    let src = "enum maybe 'a = gone | present 'a
our wrap x = maybe::present x
our read m = case m: maybe::gone -> 0, maybe::present v -> v
read (wrap true)";
    let mut expected = vec![
        ("wrap", "'a -> maybe 'a"),
        ("read", "maybe 'a -> ('a | int)"),
    ];
    check(src, &expected);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["true"]);
    let mixed = format!("{src}\nour extra x = (each x).once");
    expected.push(("extra", "'a -> opt 'b where 'a: Fold(item = 'b)"));
    check(&mixed, &expected);
    assert_eq!(compile(&mixed).run(&mut Vec::new(), 128).unwrap(), ["true"]);
}

#[test]
fn requests_from_the_failure_arm_escape_the_shallow_handler() {
    let src = CUSTOM.replace("[] -> maybe::gone", "[] -> maybe::present (decide::fork())");
    check(
        &src,
        &[("first", "'a [decide, 'r] -> ['r, decide] maybe ('a | bool)")],
    );
}

#[test]
fn an_annotated_payload_is_exported_even_when_the_tag_has_no_argument() {
    let src = "our f x: opt float = opt::just x
our out () = f 1
our empty x: opt int = opt::nil
out()
empty true";
    check(
        src,
        &[
            ("f", "float -> opt float"),
            ("out", "() -> opt float"),
            ("empty", "any -> opt int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["opt::just 1.0", "opt::nil"]
    );
    rejects("our bad x: opt int = opt::just true");
}

#[test]
fn enum_payloads_are_covariant_and_list_centers_remain_invariant() {
    let src = "our f (x:opt float) = x
our g () = f (just 1)
g()";
    check(
        src,
        &[("f", "opt float -> opt float"), ("g", "() -> opt float")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["opt::just 1.0"]
    );
    rejects(&src.replace("just 1", "just true"));
    rejects("our read (x:opt int) = x\nour bad () = read [1]");
    rejects("our read (x:opt int) = x\nour bad () = read 1");
    rejects("our pick (xs:list int) = (each xs).once\nour bad (ys:list float) = pick ys");
    rejects("enum box 'a = full 'a\nour read (x:opt int) = x\nour bad () = read (box::full 1)");
}

fn rejects(text: &str) {
    let err = Prelude::standard()
        .unwrap()
        .compile_script(text.into())
        .err()
        .expect(text);
    assert_eq!(err.cause, Cause::InconsistentTypes, "{text}");
}
