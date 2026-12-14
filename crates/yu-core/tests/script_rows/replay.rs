//! §5.9. Only the part of a guard following a visible offer can be
//! re-entered. The shallow channel handler has already returned by then.
use super::*;

const CHANNEL: &str = r#"act channel 'a:
    our ask: () -> 'a
my inner(a:[channel _] _) = catch a: channel::ask(),k -> k 1
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k "s")"#;

#[test]
fn the_same_two_operations_in_opposite_orders_have_different_clients() {
    for (expr, result) in [
        ("if GUARD: 1 else: 0", "0"),
        ("case true: _ if GUARD -> 1, _ -> 0", "0"),
        ("catch true:\n    _ if GUARD -> 1\n    _ -> 0", "0"),
        ("not GUARD", "true"),
        ("true and GUARD", "false"),
        ("GUARD or false", "false"),
        ("GUARD and true", "false"),
        ("false or GUARD", "false"),
        ("(GUARD).junction", "false"),
        ("junction::junction (GUARD)", "false"),
    ] {
        let src = |guard: &str| {
            format!(
                "{CHANNEL}\nour work ()={}\nour run ()=outer(inner(work()))",
                expr.replace("GUARD", guard)
            )
        };
        let early = src("({my x:int=channel::ask();my n=any [2,3]; false})");
        let late = src("({my n=any [2,3];my x:int=channel::ask(); false})");
        let ty = if result == "0" { "int" } else { "bool" };
        let work = format!("() -> [channel('a & int)] {ty}");
        let run = format!("() -> {ty}");
        check(&early, &[("work", &work), ("run", &run)]);
        families::conflict(&late);
        assert_eq!(
            compile(&format!("{early}\nrun ()"))
                .run(&mut Vec::new(), 128)
                .unwrap(),
            [result]
        );
    }
}

#[test]
fn deferred_comparisons_keep_order_across_generalization() {
    for helper in [true, false] {
        let script = |test: &str| {
            let body = if helper {
                format!("our test ()={test}\nour work ()=if test(): 1 else: 0")
            } else {
                format!("our work ()=if {test}: 1 else: 0")
            };
            format!("{CHANNEL}\n{body}\nour run ()=outer(inner(work()))")
        };
        let src = script("channel::ask() == any [2,3]");
        let mut expected = vec![
            ("work", "() -> [channel('a & float)] int"),
            ("run", "() -> int"),
        ];
        if helper {
            expected.insert(0, ("test", "() -> [channel('a & float), junction] bool"));
        }
        check(&src, &expected);
        assert_eq!(
            compile(&format!("{src}\nrun ()"))
                .run(&mut Vec::new(), 128)
                .unwrap(),
            ["0"]
        );
        families::conflict(&script("any [2,3] == channel::ask()"));
    }
}

#[test]
fn a_protected_offer_and_an_abort_do_not_duplicate_a_suffix() {
    let src = format!(
        "{CHANNEL}
my offer ()=junction::or()
our work f=if ({{my b=f();my v:int=channel::ask();false}}): 1 else: 0
our run ()=outer(inner(work offer))"
    );
    check(
        &src,
        &[
            ("work", "(() -> ['e] any) -> ['e, channel('a & int)] int"),
            ("run", "() -> [junction] int"),
        ],
    );
    for allow in ["junction", "_"] {
        families::conflict(&src.replace("work f=", &format!("work (f: () -> [{allow}] bool)=")));
    }
    let src = format!(
        "{CHANNEL}
our work ()=if ({{my n=junction::ret false;my x:int=channel::ask();false}}): 1 else: 0
our run ()=outer(inner(work()))"
    );
    check(
        &src,
        &[
            ("work", "() -> [channel('a & int)] int"),
            ("run", "() -> int"),
        ],
    );
    families::conflict(&format!(
        r#"{CHANNEL}
our work f=if ({{my n=any [2,3];my x:int=f();false}}):1 else:0
our run ()=outer(inner(work (\_ -> channel::ask())))"#
    ));
}

#[test]
fn fold_repeats_both_callback_stages_but_never_the_seed() {
    let script = |args: &str| {
        format!("{CHANNEL}\nour work xs=xs.fold {args}\nour run xs=outer(inner(work xs))")
    };
    for f in [
        r"0 (\s x -> {my y:int=channel::ask();0})",
        r"0 (\s -> {my y:int=channel::ask();\x -> 0})",
    ] {
        families::conflict(&script(f));
    }
    let seed = script(r"(channel::ask()) (\s x -> s)");
    check(
        &seed,
        &[
            ("work", "'a -> [channel 'b] 'b where 'a: Fold(item = 'c)"),
            ("run", "'a -> int where 'a: Fold(item = 'b)"),
        ],
    );
    assert_eq!(
        compile(&format!("{seed}\nrun [1,2]"))
            .run(&mut Vec::new(), 128)
            .unwrap(),
        ["1"]
    );
    let src = script(r"0 (\s x -> {say(channel::ask());0})");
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
    assert_eq!(
        compile(&format!("{src}\nrun [1,2]"))
            .run(&mut out, 128)
            .unwrap(),
        ["0"]
    );
    assert_eq!(out, b"1\ns\n");
}

#[test]
fn a_delayed_reply_can_widen_the_fold_accumulator() {
    let src = format!(
        r#"{CHANNEL}
our work xs=xs.fold 0 (\s x -> channel::ask())
our run xs=outer(inner(work xs))"#
    );
    let types = [
        (
            "work",
            "'a -> [channel 'b] ('b | int) where 'a: Fold(item = 'c)",
        ),
        ("run", "'a -> int | str where 'a: Fold(item = 'b)"),
    ];
    check(&src, &types);
    let calls = format!("{src}\nrun []\nrun [1]\nrun [1,2]");
    check(&calls, &types);
    assert_eq!(
        compile(&calls).run(&mut Vec::new(), 128).unwrap(),
        ["0", "1", r#""s""#]
    );
    families::conflict(&src.replace("-> channel::ask()", "-> s+channel::ask()"));
}
