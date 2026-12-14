//! §5.3. A shallow resumption can reach an outer reply on a later request.
use super::*;

const CHANNEL: &str = r#"act channel 'a:
    our ask: () -> 'a
my inner(a:[channel _] _) = catch a: channel::ask(),k -> k 1
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k "s")"#;

#[test]
fn alternatives_share_a_display_name_but_never_run_in_sequence() {
    for body in [
        "if b: channel::ask() else: channel::ask()",
        "case b: true -> channel::ask(), false -> channel::ask()",
    ] {
        let src = format!("{CHANNEL}\nour pick b={body}\nour run b=outer(inner(pick b))");
        let types = [("pick", "bool -> [channel 'a] 'a"), ("run", "bool -> int")];
        check(&src, &types);
        let called = format!("{src}\nrun false\nrun true");
        check(&called, &types);
        assert_eq!(
            compile(&called).run(&mut Vec::new(), 128).unwrap(),
            ["1", "1"]
        );
    }
    check(
        &format!("{CHANNEL}\nour pair ()=(channel::ask(),channel::ask())"),
        &[("pair", "() -> [channel('a | 'b)] ('a, 'b)")],
    );
}

#[test]
fn choice_is_retained_through_a_callback_scheme() {
    let src = format!(
        r#"{CHANNEL}
our pick c (f: _ -> [channel _] _) = if c: f() else: f()
our run ()=outer (inner (pick true (\_ -> channel::ask())))
run ()"#
    );
    check(
        &src,
        &[
            ("pick", "bool -> (() -> ['e[channel _]] 'a) -> ['e] 'a"),
            ("run", "() -> int"),
        ],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["1"]);
}

#[test]
fn one_repeating_arm_keeps_the_outer_type_in_the_union() {
    let src = format!(
        "{CHANNEL}
our pick b= if b: channel::ask() else:
    channel::ask()
    channel::ask()
our run b=outer(inner(pick b))
run true
run false"
    );
    check(
        &src,
        &[
            ("pick", "bool -> [channel('a | 'b)] 'a"),
            ("run", "bool -> int | str"),
        ],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["1", "s"]);
}

#[test]
fn later_iterations_must_accept_the_outer_reply_even_before_a_call() {
    for body in [
        "my y:int=channel::ask()",
        "my y:int=channel::ask()\n        say y",
        "my y=channel::ask()\n        y+1",
    ] {
        let src = format!(
            "{CHANNEL}
our work xs =
    for j in xs:
        {body}
    0
our run xs=outer(inner(work xs))"
        );
        families::conflict(&src);
    }
    let src = format!(
        "{CHANNEL}
our work xs =
    for j in xs: say (channel::ask())
    0
our run xs=outer(inner(work xs))
run [1,2]"
    );
    check(
        &src,
        &[
            (
                "work",
                "'a -> [channel 'b, out] int where 'a: Fold(item = 'c), 'b: Display",
            ),
            ("run", "'a -> [out] int where 'a: Fold(item = 'b)"),
        ],
    );
    let mut out = Vec::new();
    assert_eq!(compile(&src).run(&mut out, 128).unwrap(), ["0"]);
    assert_eq!(out, b"1\ns\n");
}

#[test]
fn a_different_effect_does_not_repeat_the_request() {
    let src = format!(
        "{CHANNEL}
our work ()={{say 90;my x:int=channel::ask();x}}
our run ()=outer(inner(work()))
run ()"
    );
    check(
        &src,
        &[
            ("work", "() -> [channel('a & int), out] int"),
            ("run", "() -> [out] int"),
        ],
    );
    let mut out = Vec::new();
    assert_eq!(compile(&src).run(&mut out, 128).unwrap(), ["1"]);
    assert_eq!(out, b"90\n");
}

#[test]
fn the_first_request_can_resume_before_a_different_operation() {
    let defs = r#"act channel 'a:
    our ask: () -> 'a
    our also: () -> 'a
my inner(a:[channel _] _) = catch a:
    channel::ask(),k -> k 1
    channel::also(),k -> k 2
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k "s")
my mid (a:[channel _] _)=inner a"#;
    for name in ["inner", "mid"] {
        for (arg, ty, root) in [
            ("channel::ask()", "() -> int", "1"),
            (
                "{channel::also();channel::ask()}",
                "() -> [channel 'a] int | str",
                "s",
            ),
            ("{channel::ask();channel::ask()}", "() -> int | str", "s"),
            (
                "if true: channel::ask() else: channel::also()",
                "() -> [channel int] int",
                "1",
            ),
        ] {
            let src = format!("{defs}\nour run ()=outer({name}({arg}))\nrun ()");
            check(&src, &[("run", ty)]);
            assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [root]);
        }
    }
}
