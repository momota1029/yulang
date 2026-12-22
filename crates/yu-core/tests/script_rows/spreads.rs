//! §4.3. The first field wins, even across an open scheme. A
//! fragment's immediate effects and selected callback are independent.
use super::*;

#[test]
fn open_port_and_extra_fields_are_fresh_at_each_use() {
    let src = r#"our with_port r = {..r,port:8080}
our supplied () = (with_port {port:true,}).port
our missing () = (with_port {}).port
our extra () = (with_port {other:"ok",}).other
supplied()
missing()
extra()"#;
    check(
        src,
        &[
            ("with_port", "{port?: 'a, ..} -> {port: ('a | int), ..}"),
            ("supplied", "() -> bool"),
            ("missing", "() -> int"),
            ("extra", "() -> str"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "8080", "\"ok\""]
    );
}

#[test]
fn shadowing_masks_only_the_overridden_key() {
    check(
        r#"our force r = {port:true,..r}
our via r = force r
our read r = (via r).other
our both () = via {port:{bad:0,},other:"ok"}
our nested r = (via r).other.name"#,
        &[
            ("force", "{..} -> {port: bool, ..}"),
            ("via", "{..} -> {port: bool, ..}"),
            ("read", "{other: 'a, ..} -> 'a"),
            ("both", "() -> {other: str, port: bool}"),
            ("nested", "{other: {name: 'a}, ..} -> 'a"),
        ],
    );
}

#[test]
fn immediate_requests_survive_shadowing_but_latent_rows_follow_the_winner() {
    let src = r#"act ask:
    our get: () -> int
act log:
    our emit: () -> int
my fetch x = ask::get()
my send x = log::emit()
my inside(a: [ask] _) = catch a: ask::get(), k -> 1
my outside(a: [ask] _) = catch a: ask::get(), k -> 2

my audit(a:[log] _) = catch a: log::emit(), k -> 7
our eager r = {..r, val:ask::get(), val:log::emit()}
our out () = (eager {val:true,}).val
our invoke r x = {..r,run:fetch}.run x
our call x = invoke {run:send,} x
our hidden r = {run:fetch,..r}
our go x = (hidden {run:send,}).run x
outside (audit (out()))
audit (call 1)
outside (go 1)"#;
    check(
        src,
        &[
            (
                "eager",
                "{val?: 'a, ..} -> [ask, log] {val: ('a | int), ..}",
            ),
            ("out", "() -> [ask, log] bool"),
            (
                "invoke",
                "{run?: 'a -> ['e] 'b, ..} -> 'a -> ['e, ask] ('b | int)",
            ),
            ("call", "any -> [log] int"),
            ("hidden", "{..} -> {run: any -> [ask] int, ..}"),
            ("go", "any -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["2", "7", "2"]
    );
}

#[test]
fn reopening_a_callback_does_not_bind_internal_arrow_inputs() {
    check(
        "act ask:
    our get: () -> int
act log:
    our emit: () -> int
my fetch x = ask::get()
my send x = log::emit()
my inside(a: [ask] _) = catch a: ask::get(), k -> 1
my outside(a: [ask] _) = catch a: ask::get(), k -> 2

our with_run r = {..r, run:fetch}
our wrapped r x = (with_run r).run x
our w x = wrapped {} x
our z x = wrapped {run:send,} x
our t x = wrapped {run:fetch,} x",
        &[
            (
                "with_run",
                "{run?: 'a -> ['e] 'b, ..} -> {run: 'a -> ['e, ask] ('b | int), ..}",
            ),
            (
                "wrapped",
                "{run?: 'a -> ['e] 'b, ..} -> 'a -> ['e, ask] ('b | int)",
            ),
            ("w", "any -> [ask] int"),
            ("z", "any -> [log] int"),
            ("t", "any -> [ask] int"),
        ],
    );
}

#[test]
fn spread_pattern_binds_the_original_record() {
    let src = r#"our first {x, ..r} = (r.x,r)
our ok () = (first {x:1,extra:"ok"}).1.extra
ok()"#;
    check(
        src,
        &[("first", "{x: 'a} -> ('a, {x: 'a})"), ("ok", "() -> str")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["\"ok\""]);
}

#[test]
fn repeated_spreads_are_syntax_errors_even_in_unused_declarations() {
    for record in [
        "{..a,..b}",
        "{..a,..b,x:1}",
        "{..a,x:1,..b}",
        "{x:1,..a,..b}",
    ] {
        let src = format!("our merge a b = {record}\n42");
        let e = Prelude::standard()
            .unwrap()
            .compile_script(src.clone().into())
            .err()
            .unwrap();
        assert_eq!(e.cause, Cause::Syntax);
        let start = src.find("..b").unwrap();
        assert_eq!(e.range, start..start + 2);
    }
}

#[test]
fn a_single_field_record_keeps_its_comma_before_a_later_spread() {
    for (src, expected) in [
        (
            "my a = {x: 1,}\nmy b = {y: 3,}\nmy c = {child: {..b}, ..a}\n(c.x, c.child.y)",
            "(1, 3)",
        ),
        ("my x n = n + 10\nmy a = {x: 1,}\na.x", "1"),
        ("my x n = n + 10\nmy a = {x: 1}\na", "11"),
        ("my x = 4\nmy a = {x,}\na.x", "4"),
    ] {
        assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), [expected]);
    }
}

#[test]
fn nested_records_have_independent_spreads_through_a_relay() {
    let src = r#"our merge r s = {child: {..s}, ..r}
our both () = merge {x:1,y:true} {x:"str", z:1}
our via r s = merge r s
our a () = (via {} {y:"hello",}).child.y
our b () = (via {y:true,} {y:1,}).y
a()
b()"#;
    check(
        src,
        &[
            ("merge", "{..} -> {..} -> {child: {..}, ..}"),
            ("both", "() -> {child: {x: str, z: int}, x: int, y: bool}"),
            ("via", "{..} -> {..} -> {child: {..}, ..}"),
            ("a", "() -> str"),
            ("b", "() -> bool"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["\"hello\"", "true"]
    );
}

#[test]
fn a_nested_default_supplies_a_field_missing_from_the_outer_spread() {
    let src = r#"our mix a b = {..a,x:({..b,x:1}).x}
our read a b = (mix a {..b}).x
our test () = read {} {x:true,}
our test2 () = read {x:"str",} {x:true,}
our test3 () = read {} {}
test()
test2()
test3()"#;
    check(
        src,
        &[
            (
                "mix",
                "{x?: 'a, ..} -> {x?: 'b, ..} -> {x: ('b | 'a | int), ..}",
            ),
            ("read", "{x?: 'a, ..} -> {x?: 'b, ..} -> ('a | 'b | int)"),
            ("test", "() -> bool"),
            ("test2", "() -> str"),
            ("test3", "() -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "\"str\"", "1"]
    );
}

#[test]
fn a_later_pattern_default_can_inspect_the_tail() {
    check(
        r#"our f r = {p:true,..r}
our g {x=1} = x
our read r = g (f r)
our test () = read {x:"ok",}"#,
        &[
            ("f", "{..} -> {p: bool, ..}"),
            ("g", "{x?: 'a} -> ('a | int)"),
            ("read", "{x?: 'a, ..} -> ('a | int)"),
            ("test", "() -> int | str"),
        ],
    );
}

#[test]
fn a_local_fallback_is_visible_and_a_supplied_callback_is_protected() {
    let src = "act ask:
    our get: () -> int
my fetch x = ask::get()
my inside(a: [ask] _) = catch a: ask::get(), k -> 1
my outside(a: [ask] _) = catch a: ask::get(), k -> 2
my with_run r = {..r,run:fetch}
our via r x = inside ((with_run r).run x)
our local x = via {} x
our supplied x = via {run:fetch,} x
outside (local 1)
outside (supplied 2)";
    check(
        src,
        &[
            ("via", "{run?: 'a -> ['e] 'b, ..} -> 'a -> ['e] ('b | int)"),
            ("local", "any -> int"),
            ("supplied", "any -> [ask] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1", "2"]);
}

#[test]
fn explicit_fields_before_and_after_the_spread_preserve_left_bias() {
    check(
        r#"our left s = {p:true,..s}
our right r = {..r,p:1}
our a () = left {p:{x:0,},other:true}
our b () = right {p:false, x:"ok"}
our c () = right {}"#,
        &[
            ("left", "{..} -> {p: bool, ..}"),
            ("right", "{p?: 'a, ..} -> {p: ('a | int), ..}"),
            ("a", "() -> {other: bool, p: bool}"),
            ("b", "() -> {p: bool, x: str}"),
            ("c", "() -> {p: int}"),
        ],
    );
}

#[test]
fn optional_callbacks_vary_independently_beside_fixed_and_required_fields() {
    let src = r#"act ask:
    our get: () -> int
act log:
    our emit: () -> int
my fetch x = ask::get()
my send x = log::emit()
my yes x = true
my txt x = "ok"
my handle(a:[ask] _) = catch a: ask::get(), k -> k 1
my audit(a:[log] _) = catch a: log::emit(), k -> k 2
my merge r = {fix:true,..r,first:fetch,second:send,fix:txt}
our invoke r x = ((merge r).first x,(merge r).second x,(merge r).fix,(merge r).key)
our neither x = invoke {key:0,} x
our left x = invoke {key:1,first:yes} x
our right x = invoke {key:2,second:txt} x
our both x = invoke {fix:fetch,key:3,first:yes,second:txt} x
handle (audit (neither 0))
audit (left 0)
handle (right 0)
both 0"#;
    check(
        src,
        &[
            (
                "invoke",
                concat!(
                    "{first?: 'a -> ['e] 'b, key: 'c, second?: 'a -> ['e1] 'd, ..} -> ",
                    "'a -> ['e, 'e1, ask, log] (('b | int), ('d | int), bool, 'c)"
                ),
            ),
            ("neither", "any -> [ask, log] (int, int, bool, int)"),
            ("left", "any -> [log] (bool, int, bool, int)"),
            ("right", "any -> [ask] (int, str, bool, int)"),
            ("both", "any -> (bool, str, bool, int)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        [
            "(1, 2, true, 0)",
            "(true, 2, true, 1)",
            r#"(1, "ok", true, 2)"#,
            r#"(true, "ok", true, 3)"#,
        ]
    );
}

#[test]
fn an_open_record_default_does_not_force_the_supplied_payload_to_be_a_record() {
    let src = r#"our merge r s = {..r,child:{..s}}
our empty () = merge {} {x:1,}
our provided () = merge {child:1,} {x:1,}
our mixed r s = {..r,child:{..s},other:1}
our via r s = merge r s
our extra () = (via {} {x:1,}).child.x
our other () = (via {child:"ok",} {}).child
extra()
other()"#;
    let merged = "{child?: 'a, ..} -> {..} -> {child: ('a | {..}), ..}";
    check(
        src,
        &[
            ("merge", merged),
            ("empty", "() -> {child: {x: int}}"),
            ("provided", "() -> {child: int}"),
            (
                "mixed",
                "{child?: 'a, other?: 'b, ..} -> {..} -> {child: ('a | {..}), other: ('b | int), ..}",
            ),
            ("via", merged),
            ("extra", "() -> int"),
            ("other", "() -> str"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["1", "\"ok\""]
    );
}

#[test]
fn a_nested_demand_constrains_both_inputs_but_only_the_selected_payload_flows_out() {
    let src = r#"our merge r s = {..r,child:s}
our read r s = (merge r s).child.x
our a () = read {child:{x:"ok",},} {x:1,}
our b () = read {} {x:true,}
a()
b()"#;
    check(
        src,
        &[
            ("merge", "{child?: 'a, ..} -> 'b -> {child: ('b | 'a), ..}"),
            ("read", "{child?: {x: 'a}, ..} -> {x: 'b} -> ('b | 'a)"),
            ("a", "() -> str"),
            ("b", "() -> bool"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["\"ok\"", "true"]
    );
}

#[test]
fn specializing_a_generalized_read_keeps_its_fallback_requirement() {
    for src in [
        "our read r s = {..r,child:s}.child.x\nour bad () = read {child:{x:1,},} {}",
        "our read r s = {..r,child:s}.child.x\nour bad () = read {child:{},} {x:1,}",
        "our merge r s = {..r,child:{..s}}\nour read r s = (merge r s).child.x\nour bad () = read {child:{x:1,},} {}",
    ] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("accepted {src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn nested_callback_selection_preserves_handler_hygiene() {
    let src = r#"act ask:
    our get: () -> int
my fetch x = ask::get()
my pure x = 9
my current(a:[ask] _) = catch a: ask::get(), k -> 1
my outside(a:[ask] _) = catch a: ask::get(), k -> 2
our pick r = {..r,child:{run:fetch,}}
our invoke r x = current ((pick r).child.run x)
our local x = invoke {} x
our protected x = invoke {child:{run:fetch,},} x
our hidden x = invoke {child:{run:pure,},} x
outside (local 0)
outside (protected 0)
outside (hidden 0)"#;
    // Naming the consumer after a field cannot introduce a cycle.
    for name in ["invoke", "run"] {
        let src = &src.replace("invoke", name);
        check(
            src,
            &[
                (
                    "pick",
                    "{child?: 'a, ..} -> {child: ('a | {run: any -> [ask] int}), ..}",
                ),
                (
                    name,
                    "{child?: {run: 'a -> ['e] 'b}, ..} -> 'a -> ['e] ('b | int)",
                ),
                ("local", "any -> int"),
                ("protected", "any -> [ask] int"),
                ("hidden", "any -> int"),
            ],
        );
        assert_eq!(
            compile(src).run(&mut Vec::new(), 128).unwrap(),
            ["1", "2", "9"]
        );
    }
}

#[test]
fn a_recursive_consumer_requires_only_the_unmasked_key() {
    let src = "my set r = {flag:true,..r}
our call r b = if b: (set r).extra else: call r true
our go () = call {extra:1,} false
go()";
    check(
        src,
        &[
            ("call", "{extra: 'a, ..} -> bool -> 'a"),
            ("go", "() -> int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1"]);
}

#[test]
fn a_missing_required_field_or_nonrecord_is_rejected_before_execution() {
    for source in [
        "our f r = {..r,port:0}\nour bad () = (f {}).x",
        "our f r = {..r,x:0}\nour bad () = f 5",
        "our f r = {x:true,..r}\nour bad () = (f {x:0,}).x 3",
        "our f r = {..r}\nour bad () = f (1,2)",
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
fn closed_spread_keeps_first_field_and_evaluates_both_initializers() {
    let src = r#"pub first() = {
    my r = {x:1,}
    {x:{say 2; 2},..r}.x
}
pub second() = {
    my r = {x:1,}
    {..r,x:{say 3; 3}}.x
}
(first(), second())"#;
    check(
        src,
        &[("first", "() -> [out] int"), ("second", "() -> [out] int")],
    );
    let mut stdout = Vec::new();
    assert_eq!(compile(src).run(&mut stdout, 128).unwrap(), ["(2, 1)"]);
    assert_eq!(stdout, b"2\n3\n");
}
