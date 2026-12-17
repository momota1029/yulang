//! §5.5c, §7.3. A choice of functions must preserve all their stages.
use super::*;

const REQUEST: &str = "act ask:
    our get: () -> int
my take(x: [ask] _) = catch x:
    ask::get(), k -> take (k 9)
    v -> v
my outer(x: [ask] _) = catch x:
    ask::get(), k -> outer (k 27)
    v -> v
my source x = ask::get()
my later(x: [_] _) y = x
";

fn reject_pure(source: &str) {
    let prelude = Prelude::standard().unwrap();
    let inspect = prelude.inspect_script(source.into()).err().unwrap();
    assert_eq!(inspect.cause, Cause::InconsistentTypes, "{source}");
    let compile = prelude.compile_script(source.into()).err().unwrap();
    assert_eq!(compile.cause, Cause::InconsistentTypes, "{source}");
}

fn results(source: &str, types: &[(&str, &str)], values: &[&str]) {
    check(source, types);
    assert_eq!(compile(source).run(&mut Vec::new(), 64).unwrap(), values);
}

#[test]
fn a_handler_around_an_unsaturated_choice_cannot_handle_the_next_application() {
    let src = format!(
        "{REQUEST}my alt(x: [_] _) y = x + 1
my run b f g (h: _ -> [_] _) x = (if b: f else: g) (h x)
our check b = run b later alt source 0
our invoke b = (take (check b)) 42
outer (invoke true)
outer (invoke false)"
    );
    let types = &[
        ("check", "bool -> any -> [ask] int"),
        ("invoke", "bool -> [ask] int"),
    ];
    results(&src, types, &["27", "28"]);
    results(
        &src.replace("(if b: f else: g) (h x)", "if b: f (h x) else: g (h x)"),
        types,
        &["27", "28"],
    );
    reject_pure(&src.replace("invoke b =", "invoke (b): [] int ="));
    results(
        &src.replace("check b =", "check (b): [] _ ="),
        types,
        &["27", "28"],
    );
}

#[test]
fn immediate_use_does_not_erase_a_deferred_route_for_the_same_operation() {
    let src = format!(
        "{REQUEST}my strict x y = x + 1
my run b f = (if b: f else: strict) (ask::get())
our check b = run b later
our invoke b = (take (check b)) 42
outer (invoke true)
outer (invoke false)"
    );
    let types = &[
        ("check", "bool -> [ask] any -> [ask] int"),
        ("invoke", "bool -> [ask] int"),
    ];
    results(&src, types, &["27", "10"]);
    reject_pure(&src.replace("invoke b =", "invoke (b): [] int ="));
}

#[test]
fn a_local_alias_does_not_let_a_delayed_choice_open_an_ungranted_callback() {
    for (grant, check, invoke, values) in [
        ("[_] ", "bool -> any -> int", "bool -> int", ["9", "10"]),
        ("[ask] ", "bool -> any -> int", "bool -> int", ["9", "10"]),
        (
            "",
            "bool -> any -> [ask] int",
            "bool -> [ask] int",
            ["27", "28"],
        ),
    ] {
        let param = if grant.is_empty() {
            "h".to_owned()
        } else {
            format!("(h: _ -> {grant}_)")
        };
        let src = format!(
            "{REQUEST}my handle(x: [ask] _) y = take x
my alt(x: [_] _) y = take x + 1
my run b f g {param} x = {{ my u = if b: f else: g; my v y = u (h y); v x }}
our check b = run b handle alt source 0
our invoke b = (check b) 42
outer (invoke true)
outer (invoke false)"
        );
        results(&src, &[("check", check), ("invoke", invoke)], &values);
    }
}

#[test]
fn the_initial_callback_is_selectable_even_when_recursion_later_replaces_it() {
    for (args, body, call) in [
        (
            "(n:int, b:bool, f, g, k)",
            "if n == 0: (if b: f else: g) (ask::get()) else: go(n - 1, b, k, g, k)",
            "go n b id skip skip",
        ),
        (
            "(n:int, f, g, k, b:bool)",
            "if n == 0: f (ask::get()) else: if b: go(n - 1, g, g, k, b) else: go(n - 1, k, g, k, b)",
            "go n id skip skip b",
        ),
    ] {
        let src = format!(
            "{REQUEST}my skip(x:[_] _) = 2
my id x = x
my go{args} = {body}
our check(n:int, b:bool) = {call}"
        );
        check(&src, &[("check", "int -> bool -> [ask] int")]);
        reject_pure(&src.replace("check(n:int, b:bool) =", "check(n:int, b:bool): [] int ="));
    }
}

#[test]
fn another_scc_member_does_not_supply_an_extra_strict_argument() {
    let src = format!("{REQUEST}my id x = x
my skip(x:[_] _) = 2
my go(n:int, f, g, k, b:bool) = if n == 0: (if b: f else: g) (ask::get()) else: again(n - 1, g, k, b)
my again(n:int, g, k, b:bool) = go(n, skip, g, k, b)
our first n b = go n id skip skip b
our neither n b = go n skip skip skip b
our second n b = go n skip id skip b
our unused n b = go n skip skip id b");
    let types = &[
        ("first", "int -> bool -> [ask] int"),
        ("neither", "int -> bool -> int"),
        ("second", "int -> bool -> [ask] int"),
        ("unused", "int -> bool -> int"),
    ];
    check(&src, types);
    let inline = src.replace(
        "again(n - 1, g, k, b)\nmy again(n:int, g, k, b:bool) = go(n, skip, g, k, b)",
        "go(n - 1, skip, g, k, b)",
    );
    check(&inline, types);
}

#[test]
fn a_default_is_potentially_strict_without_losing_a_later_use() {
    let src = format!(
        "{REQUEST}my drop(x: [_] _) y = 1
my read {{run=later}} = run (ask::get())
my choose b = if b: ({{run:drop,}}) else: ({{}})
our both b = read (choose b)
our empty () = read ({{}})
our apply b = (take (both b)) 42
outer (apply true)
outer (apply false)"
    );
    results(
        &src,
        &[
            ("both", "bool -> [ask] any -> [ask] int"),
            ("empty", "() -> [ask] any -> [ask] int"),
            ("apply", "bool -> [ask] int"),
        ],
        &["1", "27"],
    );
    reject_pure(&src.replace("apply b =", "apply (b): [] int ="));
    results(
        &src.replace("run=later", "run=drop"),
        &[
            ("both", "bool -> [ask] any -> int"),
            ("empty", "() -> [ask] any -> int"),
            ("apply", "bool -> int"),
        ],
        &["1", "1"],
    );
}
