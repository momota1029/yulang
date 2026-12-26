//! §7.3. The optional release marker does not supply its own input.
use super::*;

const COMBINATORS: &str = "my compose f (g: _ -> [ask] _) x = f (g x)
my hidden f g x = f (g x)
my exposed f (g: _ -> [_] _) x = f (g x)
my drop (a: [ask] _) = 1
my skip (a: [_] _) = 2
my send (a: [_] _) = log::get()
my strict a = 3
my later (a: [ask] _) y = a
my after (a: [ask] _) y = complete a
my delayed (a: [ask] _) f = f a
my pass f (a: [ask] _) = f a
";

#[test]
fn release_does_not_evaluate_an_unused_computation() {
    let src = format!(
        "{REQUESTS}{COMBINATORS}our unused x = compose drop source x
our protected x = hidden drop source x
our skipped x = exposed skip other x
our own x = compose send source x
our eager x = compose strict source x
our mixed b x = compose (if b: drop else: strict) source x
outer (unused 1)
outer (protected 1)
outer (skipped 1)
outer (own 1)
outer (eager 1)
outer (mixed true 1)
outer (mixed false 1)"
    );
    check(
        &src,
        &[
            ("unused", "any -> int"),
            ("protected", "any -> int"),
            ("skipped", "any -> int"),
            ("own", "any -> [log] int"),
            ("eager", "any -> [ask] int"),
            ("mixed", "bool -> any -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["1", "1", "2", "21", "20", "1", "20"]
    );
}

#[test]
fn a_computation_can_reach_only_a_later_arrow() {
    let src = format!(
        "{REQUESTS}{COMBINATORS}our deferred x = compose later source x
our caught x = compose after source x
our guarded x = hidden after source x
our nested x = compose (pass complete) source x
our ignored x = compose delayed source x drop
our handled x = compose delayed source x complete
outer (deferred 1 2)
outer (caught 1 2)
outer (guarded 1 2)
outer (nested 1)
outer (ignored 1)
outer (handled 1)"
    );
    check(
        &src,
        &[
            ("deferred", "any -> any -> [ask] int"),
            ("caught", "any -> any -> int"),
            ("guarded", "any -> any -> [ask] int"),
            ("nested", "any -> int"),
            ("ignored", "any -> int"),
            ("handled", "any -> int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["20", "10", "20", "10", "1", "10"]
    );
}

#[test]
fn conditional_release_survives_regeneralizing_a_later_callback() {
    let src = format!(
        "{REQUESTS}{COMBINATORS}our via f (g: _ -> [ask] _) x = compose delayed g x f
our stage (g: _ -> [ask] _) x = compose delayed g x
our captured x = via complete source x
our ignored x = stage source x drop
our eager x = stage source x strict
outer (captured 1)
outer (ignored 1)
outer (eager 1)"
    );
    check(
        &src,
        &[
            (
                "via",
                "('a ['e] -> ['d] 'b) -> ('c -> ['e[ask]] 'a) -> 'c -> ['d, 'e?] 'b",
            ),
            (
                "stage",
                "('a -> ['e[ask]] 'b) -> 'a -> ('b ['e] -> ['d] 'c) -> ['d, 'e?] 'c",
            ),
            ("captured", "any -> int"),
            ("ignored", "any -> int"),
            ("eager", "any -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["10", "1", "20"]
    );
}

#[test]
fn concrete_sources_remain_conditional_but_independent_emissions_survive() {
    let src = format!(
        "{REQUESTS}{COMBINATORS}my hit f = f (ask::get())
my named f = compose f source 1
my masked f = hidden f source 1
my wait x = compose delayed source x
my run f x = wait x f
my both f = f (ask::get()) + ask::get()
our first x = hit drop
our second x = hit inner
our third x = named complete
our fourth x = masked drop
our fifth x = masked inner
our sixth x = run complete x
our seventh x = run strict x
our eighth x = both inner
outer (first 1)
outer (second 1)
outer (third 1)
outer (fourth 1)
outer (fifth 1)
outer (sixth 1)
outer (seventh 1)
outer (eighth 1)"
    );
    check(
        &src,
        &[
            ("first", "any -> int"),
            ("second", "any -> int"),
            ("third", "any -> int"),
            ("fourth", "any -> int"),
            ("fifth", "any -> [ask] int"),
            ("sixth", "any -> int"),
            ("seventh", "any -> [ask] int"),
            ("eighth", "any -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["1", "10", "10", "1", "20", "10", "20", "20"]
    );
}

#[test]
fn partial_application_preserves_the_remaining_permission() {
    let src = format!(
        "{REQUESTS}{COMBINATORS}our part f = compose f
my stored = compose complete
my wrap f g x = compose f g x
our passed x = part complete source x
our saved x = stored source x
our unused x = part drop source x
our guarded x = wrap inner source x
outer (passed 1)
outer (saved 1)
outer (unused 1)
outer (guarded 1)"
    );
    check(
        &src,
        &[
            (
                "part",
                "('a ['e] -> ['d] 'b) -> ('c -> ['e[ask]] 'a) -> 'c -> ['d, 'e?] 'b",
            ),
            ("passed", "any -> int"),
            ("saved", "any -> int"),
            ("unused", "any -> int"),
            ("guarded", "any -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["10", "10", "1", "20"]
    );
}

#[test]
fn signed_release_cannot_create_a_route_even_for_protected_inputs() {
    use yu_core::effect::{Mark, infer::Row};
    let script = compile("our compose f g x = f (g x)");
    let compose = &script.schemes()[0].1;
    let own = Mark {
        parent: 7,
        op: 1,
        weight: vec![0],
    };
    let previous = Mark {
        weight: vec![-1],
        ..own.clone()
    };
    let input: Row = [own.clone(), previous].into();
    let args = [Row::new(), Row::new(), Row::new()];
    let activate = |used, emitted| {
        compose
            .activate_routes(
                &[emitted, input.clone()],
                &args,
                |i| {
                    assert_eq!(i, 0);
                    used
                },
                |_, _| panic!("hidden input"),
            )
            .unwrap()
            .steps
            .pop()
            .unwrap()
    };
    assert_eq!(activate(false, Row::new()), Row::new());
    assert_eq!(activate(false, [own.clone()].into()), [own].into());
    assert_eq!(activate(true, Row::new()), input);
}

#[test]
fn same_operation_uses_each_callbacks_own_path() {
    let src = format!(
        "{REQUESTS}{COMBINATORS}my pair f g = f (ask::get()) + g (ask::get())
my repeat f = f (ask::get()) + f (ask::get())
our both x = pair inner drop
our left x = pair strict drop
our right x = pair drop strict
our none x = repeat drop
our caught x = repeat inner
outer (both 1)
outer (left 1)
outer (right 1)
outer (none 1)
outer (caught 1)"
    );
    check(
        &src,
        &[
            ("both", "any -> int"),
            ("left", "any -> [ask] int"),
            ("right", "any -> [ask] int"),
            ("none", "any -> int"),
            ("caught", "any -> int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["11", "20", "20", "2", "20"]
    );
}

#[test]
fn nested_calls_require_an_independent_path_at_every_stage() {
    let src = format!(
        "{REQUESTS}{COMBINATORS}our chain f g x = f (g (x 0))
my echo x=x
my count (a:[ask] _) = 42
my produce x=log::get()
our first x = chain drop produce source
our second x = chain echo drop source
our third x = chain echo produce source
our fourth x = chain inner count source
our fifth x = chain count echo source
outer (first 1)
outer (second 1)
outer (third 1)
outer (fourth 1)
outer (fifth 1)"
    );
    check(
        &src,
        &[
            (
                "chain",
                "('a ['e] -> ['d] 'b) -> ('c ['e1] -> ['e] 'a) -> (int -> ['e1] 'c) -> ['d, 'e?, 'e1?] 'b",
            ),
            ("first", "any -> int"),
            ("second", "any -> int"),
            ("third", "any -> [ask, log] int"),
            ("fourth", "any -> int"),
            ("fifth", "any -> int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["1", "1", "20", "42", "42"]
    );
}
