//! §§3.3, 3b.3. A caller sees the entire arrow. Presence selects the
//! value and effects of the default only at execution time.
use super::*;

const ASK: &str = "act ask:
    our get: () -> int
my outer(a: [ask] _) = catch a: ask::get(), k -> 99
";

#[test]
fn defaults_are_charged_to_the_stage_that_binds_the_record() {
    let src = &format!(
        "{ASK}our pick {{x=ask::get()}} y=x
our a () = pick(x=true)
our part () = pick {{}}
our later r = (pick(r),r.x)
outer (part() 1)
a() 0"
    );
    check(
        src,
        &[
            ("pick", "{x?: 'a} -> [ask] any -> ('a | int)"),
            ("a", "() -> [ask] any -> int | bool"),
            ("part", "() -> [ask] any -> int"),
            ("later", "{x: 'a} -> [ask] (any -> ('a | int), 'a)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["99", "true"]
    );
}

#[test]
fn a_record_default_contributes_its_row_and_record_lower_even_when_supplied() {
    let src = &format!(
        r#"{ASK}our pick {{child={{x:ask::get(),}}}} y = child
our skip () = pick(child=true)
our part () = pick {{}}
our relay r y = pick r y
our missing () = (relay(0)).x
our supplied () = relay(1, child="ok")
outer (missing())
supplied()
skip() 0"#
    );
    check(
        src,
        &[
            ("pick", "{child?: 'a} -> [ask] any -> ('a | {x: int})"),
            ("skip", "() -> [ask] any -> (bool | {x: int})"),
            ("part", "() -> [ask] any -> {x: int}"),
            ("relay", "{child?: 'a} -> any -> [ask] ('a | {x: int})"),
            ("missing", "() -> [ask] int"),
            ("supplied", "() -> [ask] (str | {x: int})"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["99", "\"ok\"", "true"]
    );
}

#[test]
fn projecting_a_pattern_default_keeps_the_requirement_on_both_sources() {
    let src = r#"our read s {child=s} = child.name
our left () = read {name:"ok",} {child:{name:true,},}
our right () = read {name:"ok",} {}
left()
right()"#;
    check(
        src,
        &[
            ("read", "{name: 'a} -> {child?: {name: 'b}} -> ('a | 'b)"),
            ("left", "() -> str | bool"),
            ("right", "() -> str"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "\"ok\""]
    );
    let bad = "our read s {child=s} = child.name\nour bad () = read {} {child:{name:true,},}";
    let err = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn omission_and_named_packing_are_fresh_per_application() {
    let src = &format!(
        "{ASK}our pick {{x=ask::get()}} y = x
our relay r y = pick r y
our v () = relay(2)
our e () = relay(2,x=true)
our delay r = (relay(r),r.x)
outer (v())
e()"
    );
    check(
        src,
        &[
            ("pick", "{x?: 'a} -> [ask] any -> ('a | int)"),
            ("relay", "{x?: 'a} -> any -> [ask] ('a | int)"),
            ("v", "() -> [ask] int"),
            ("e", "() -> [ask] int | bool"),
            ("delay", "{x: 'a} -> (any -> [ask] ('a | int), 'a)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["99", "true"]
    );
}

#[test]
fn an_optional_record_can_arrive_through_an_unresolved_call() {
    let src = "use std::list::*
my hide(p):{data?:list int}=p
my wrap(b:bool,p,q)=if b: hide(p) else: q
my read(p)=case p:
    {data} -> data[0]
    _ -> 0
my get n p=(n, read p)
my load=get 5
(read(wrap(true,{},{})),load(wrap(true,{data:[41,42],},{})))";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["(0, (5, 41))"]
    );
}

#[test]
fn an_omitted_record_can_return_a_handler_before_the_first_positional() {
    let src = format!(
        "{ASK}my stop(x: [ask] _) = catch x: ask::get(), k -> 1
my relay g = g
my accept {{x=3}} = relay stop
outer (accept(ask::get()))"
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["1"]);
}

#[test]
fn a_later_name_shifts_the_first_computation_before_evaluation() {
    let src = &format!(
        "{ASK}my stop(x: [ask] _) = catch x: ask::get(), k -> 1
our accept {{x=3}} (a: [ask] _) = stop a
our head() = accept(x=4, ask::get())
our tail() = accept(ask::get(), x=4)
our omit() = accept(ask::get())
outer (head())
outer (tail())
outer (omit())"
    );
    check(
        src,
        &[
            ("accept", "{x?: any} -> 'a [ask, 'r] -> ['r] ('a | int)"),
            ("head", "() -> int"),
            ("tail", "() -> int"),
            ("omit", "() -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["1", "1", "1"]
    );
}

#[test]
fn default_reads_the_preceding_binding_by_value() {
    let src = r#"our pick {x=1,y=x} = y
our f () = pick(y=true)
our g () = pick(x="x")
our h () = pick({})
f()
g()
h()"#;
    check(
        src,
        &[
            ("pick", "{x?: 'a, y?: 'b} -> ('a | 'b | int)"),
            ("f", "() -> int | bool"),
            ("g", "() -> int | str"),
            ("h", "() -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "\"x\"", "1"]
    );
}

#[test]
fn a_preceding_callback_is_only_called_for_the_missing_key() {
    let src = &format!(
        "{ASK}our callback {{f,x=f 0}} = x
my fetch x=ask::get()
our one ()=callback(f=fetch,x=true)
our two ()=callback(f=fetch)
our three f=callback(f=f)
one()
outer (two())"
    );
    check(
        src,
        &[
            ("callback", "{f: int -> ['e] 'a, x?: 'b} -> ['e] ('b | 'a)"),
            ("one", "() -> [ask] int | bool"),
            ("two", "() -> [ask] int"),
            ("three", "(int -> ['e] 'a) -> ['e] 'a"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "99"]
    );
}

#[test]
fn an_inner_handler_sees_the_default_but_not_a_protected_field() {
    let src = &format!(
        "{ASK}my fetch x = ask::get()
our w {{f=fetch}} x = f x
our h r x = catch w r x: ask::get(), k -> 1
our miss x = h {{}} x
our yes x = h {{f:fetch,}} x
outer (miss 1)
outer (yes 1)"
    );
    check(
        src,
        &[
            ("w", "{f?: 'a -> ['e] 'b} -> 'a -> ['e, ask] ('b | int)"),
            ("h", "{f?: 'a -> ['e] 'b} -> 'a -> ['e] ('b | int)"),
            ("miss", "any -> int"),
            ("yes", "any -> [ask] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1", "99"]);
}

#[test]
fn the_relay_boundary_survives_reopening_a_default() {
    let src = &format!(
        "{ASK}our f h {{x=h 1}} y = x
our rel h r = catch f h r 0: ask::get(), k -> 1
my fetch x = ask::get()
our missing () = rel fetch {{}}
our supplied () = rel fetch {{x: true,}}
outer (missing())
outer (supplied())"
    );
    check(
        src,
        &[
            ("f", "(int -> ['e] 'a) -> {x?: 'b} -> ['e] any -> ('a | 'b)"),
            (
                "rel",
                "(int -> ['e] 'a) -> {x?: 'b} -> ['e] ('a | 'b | int)",
            ),
            ("missing", "() -> [ask] int"),
            ("supplied", "() -> [ask] int | bool"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["99", "true"]
    );
}

#[test]
fn a_returned_record_keeps_optional_and_extra_fields() {
    let src = &format!(
        "{ASK}our read {{x=ask::get()}} = x
our keep r = {{
    my x = read r
    r
}}
our get () = read (keep {{x:\"hello\",}})
our passthrough () = (keep {{x:true, y: \"hi\"}}).y
get()
passthrough()"
    );
    check(
        src,
        &[
            ("read", "{x?: 'a} -> [ask] ('a | int)"),
            ("keep", "{x?: 'a} -> [ask] {x?: 'a}"),
            ("get", "() -> [ask] int | str"),
            ("passthrough", "() -> [ask] str"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["\"hello\"", "\"hi\""]
    );
}

#[test]
fn a_join_retains_the_present_branch_for_a_subsequent_default() {
    let src = &format!(
        "{ASK}our read {{x=ask::get()}} = x
our both b = if b: ({{x:true,}}) else: ({{z:\"hi\",}})
our tested b = read (both b)"
    );
    check(
        src,
        &[
            ("read", "{x?: 'a} -> [ask] ('a | int)"),
            ("both", "bool -> {}"),
            ("tested", "bool -> [ask] int | bool"),
        ],
    );
}

#[test]
fn a_recursive_peer_is_not_an_independent_source_of_absence() {
    let src = &format!(
        "{ASK}our w {{x=ask::get()}} = x
our a r = if true: w r else: b r
our b r = a r
our good () = b {{x:true,}}
our bad () = b {{}}
good()
outer (bad())"
    );
    check(
        src,
        &[
            ("w", "{x?: 'a} -> [ask] ('a | int)"),
            ("a", "{x?: 'a} -> [ask] ('a | int)"),
            ("b", "{x?: 'a} -> [ask] ('a | int)"),
            ("good", "() -> [ask] int | bool"),
            ("bad", "() -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "99"]
    );
}

#[test]
fn named_callbacks_survive_partial_application_and_pipe() {
    let src = r#"our apply {run} value=run value
our named f x=apply(x,run=f)
our once f x=apply(run=f) x
our piped f x=x | apply(run=f)
our partial f=apply(run=f)
our again f x=partial f x"#;
    check(
        src,
        &[
            ("apply", "{run: 'a -> ['e] 'b} -> 'a -> ['e] 'b"),
            ("named", "('a -> ['e] 'b) -> 'a -> ['e] 'b"),
            ("once", "('a -> ['e] 'b) -> 'a -> ['e] 'b"),
            ("piped", "('a -> ['e] 'b) -> 'a -> ['e] 'b"),
            ("partial", "('a -> ['e] 'b) -> 'a -> ['e] 'b"),
            ("again", "('a -> ['e] 'b) -> 'a -> ['e] 'b"),
        ],
    );
}

#[test]
fn supplied_record_and_computation_variables_are_classified_before_forcing() {
    let src = &format!(
        "{ASK}my stop(x: [ask] _) = catch x: ask::get(), k -> 1
our accept {{x=3}} (a: [ask] _) = stop a
our relay (a: [ask] int) = accept(a)
my opts = {{x:true,}}
our explicit () = accept(opts,ask::get())
outer (relay (ask::get()))
outer (explicit())"
    );
    check(
        src,
        &[
            ("accept", "{x?: any} -> 'a [ask, 'r] -> ['r] ('a | int)"),
            ("relay", "int [ask, 'r] -> ['r] int"),
            ("explicit", "() -> int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["1", "1"]);
}

#[test]
fn a_shadowed_named_expression_remains_strict() {
    let src = &format!(
        "{ASK}our choose {{width=ask::get()}} y = width
our v () = choose(1,width=true,width=ask::get())
outer (v())"
    );
    check(
        src,
        &[
            ("choose", "{width?: 'a} -> [ask] any -> ('a | int)"),
            ("v", "() -> [ask] int | bool"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["99"]);
}

#[test]
fn supplying_the_field_cannot_narrow_the_arrow() {
    for body in [
        "our bad () : [] _ = h(2,n=true)",
        "our bad () : bool = h(2,n=true)",
        "our bad () = if h(2,n=true): 1 else: 0",
        "if h(2,n=true): 1 else: 0",
    ] {
        let src = format!("{ASK}my h {{n=ask::get()}} x=n\n{body}");
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("accepted {body}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{body}");
    }
}

#[test]
fn a_field_on_only_one_alternative_conflicts_with_an_effect_method() {
    let src = "act p:
    our get: () -> int
    our stop(x: [p] _) = catch x:
        get(), k -> 42
        v -> v
our pick {x=p::get()} = x
our via r = pick r
our stop_missing () = (via {}).stop
our stop_scalar () = (via {x: 23,}).stop
our explicit () = p::stop (via {x: {stop: 23,},})
stop_missing()
stop_scalar()
my _ = explicit()";
    let pick = "{x?: 'a} -> [p] ('a | int)";
    check(
        src,
        &[
            ("pick", pick),
            ("via", pick),
            ("stop_missing", "() -> int"),
            ("stop_scalar", "() -> int"),
            ("explicit", "() -> (int | {stop: int})"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["42", "23"]);
    let defs = src.split("our stop_missing").next().unwrap();
    for prefix in ["", "our bad () = "] {
        for receiver in [
            "via {x: {stop: 23,},}",
            "if true: ({stop:23,}) else: p::get()",
            "if true: p::get() else: ({stop:23,})",
            "if true: ({stop:23,}) else: ({x:p::get(),})",
        ] {
            let bad = format!("{defs}{prefix}({receiver}).stop");
            let err = Prelude::standard()
                .unwrap()
                .compile_script(bad.clone().into())
                .err()
                .unwrap_or_else(|| panic!("accepted {bad}"));
            assert_eq!(err.cause, Cause::Ambiguous("stop".into()), "{bad}");
            assert_eq!(&bad[err.range], ".stop");
        }
    }
    // Even with no operation sent at runtime the selected method runs
    // its ordinary return arm. A common field still wins over the method.
    let defs = defs.replace("v -> v", "v -> 9");
    let source = format!(
        "{defs}our typed () = (pick {{x:23,}}).stop
our field () = (if true: ({{stop:23,}}) else: ({{stop:p::get(),}})).stop
typed()
catch field(): p::get(), k -> 42"
    );
    check(
        &source,
        &[
            ("pick", pick),
            ("via", pick),
            ("typed", "() -> int"),
            ("field", "() -> [p] int"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["9", "23"]
    );
}

#[test]
fn unknown_record_shape_waits_and_only_c_calls_insert_before_unit() {
    let src = "our get {x=1} y=x\nour either a = get(a)\neither 3\neither {x:true,} 3";
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types[1].1, None);
    assert_eq!(code.run(&mut Vec::new(), 64).unwrap(), ["1", "true"]);
    for call in ["get()", "get(())"] {
        let source = format!("our get {{x=1}} y=x\nour value () = {call}\nvalue()");
        assert_eq!(compile(&source).run(&mut Vec::new(), 64).unwrap(), ["1"]);
    }
    for source in [
        "our get {x=1} y=x\nour bad () = get ()",
        "our get {x=1} y=x\nour bad () = get 2",
        "our check {x=true} = if x: 1 else: 2\nour bad () = check(x=1)",
        "our bad {x=1} = if x: 1 else: 2",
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
fn a_non_record_domain_passes_the_result_to_comparisons_in_every_call_style() {
    for call in ["weighted s 2", "weighted s: 2", "weighted(s, 2)"] {
        let source = format!(
            "struct scale {{n:int}}
my weighted(s: scale, i: int) = s.n*i
our below(s: scale, limit) = {{ my w = {call}; w < limit }}"
        );
        check(&source, &[("below", "scale -> float -> bool")]);
    }
}

#[test]
fn omitted_c_style_record_runs_defaults_before_written_positionals() {
    let source = r#"our f {x = {say "def"; 4}} z q = x + z + q
our typed(z: int) = z
say: f({say "first"; typed 1}, {say "second"; 2})
say: f({}, {say "first"; typed 1}, {say "second"; 2})
say: f({x: 8,}, {say "first"; typed 1}, {say "second"; 2})"#;
    let mut stdout = Vec::new();
    compile(source).run(&mut stdout, 128).unwrap();
    assert_eq!(
        stdout,
        b"def\nfirst\nsecond\n7\ndef\nfirst\nsecond\n7\nfirst\nsecond\n11\n"
    );
}

#[test]
fn dropping_a_default_continuation_skips_written_positionals() {
    let source = r#"act stop:
    our halt: () -> int
our f {x = {say "def"; stop::halt()}} z = x + z
our outer(a: [stop] _) = catch a: stop::halt(), k -> 99
say: outer (f({say "pos"; 1}))
say: outer (f({}, {say "pos"; 1}))"#;
    let mut stdout = Vec::new();
    compile(source).run(&mut stdout, 128).unwrap();
    assert_eq!(stdout, b"def\n99\ndef\n99\n");
}
