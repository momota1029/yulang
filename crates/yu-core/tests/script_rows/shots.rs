//! §5.3. Continuation use is distinct from forwarding the same action.
use super::*;

const DEFS: &str = r#"act channel 'a:
    our ask: () -> 'a
my inner(a:[channel _] _) = catch a: channel::ask(),k -> k 1
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k "s")
act choice:
    our pick: () -> bool"#;
const EARLY: &str = "{my x:int=channel::ask();my b=choice::pick(); 0}";
const LATE: &str = "{my b=choice::pick();my x:int=channel::ask(); 0}";
const CLIENT: &str = "our run ()=outer(inner(work()))";
const BARE: [(&str, &str); 2] = [
    ("work", "() -> [channel('a & int), choice] int"),
    ("run", "() -> [choice] int"),
];
const AGAIN: [(&str, &str); 2] = [
    ("work", "() -> [channel('a & int)] int"),
    ("run", "() -> int"),
];

fn named(arm: &str, body: &str) -> String {
    format!(
        "{DEFS}\nmy handle (a:[choice] _) = catch a: choice::pick(),k -> {arm}\nour work ()=handle({body})\n{CLIENT}"
    )
}

fn accepts(src: &str, types: &[(&str, &str)]) {
    check(src, types);
    let called = format!("{src}\nrun ()");
    check(&called, types);
    assert_eq!(compile(&called).run(&mut Vec::new(), 128).unwrap(), ["0"]);
}

#[test]
fn a_single_shot_and_the_residual_share_one_execution() {
    for (arm, types) in [
        ("k true", &BARE),
        ("if true: k true else: k false", &BARE),
        ("handle(k true)", &AGAIN),
    ] {
        for body in [EARLY, LATE] {
            accepts(&named(arm, body), types);
        }
    }
    for body in [EARLY, LATE] {
        let inline =
            format!("{DEFS}\nour work ()=catch ({body}): choice::pick(),k -> k true\n{CLIENT}");
        accepts(&inline, &BARE);
    }
}

#[test]
fn only_later_requests_can_reach_the_outer_channel_on_a_second_shot() {
    for (arm, types) in [
        ("k true + k false", &BARE),
        ("{my v=k true; k false}", &BARE),
        ("handle(k true) + k false", &BARE),
        ("k true + handle(k false)", &BARE),
        ("handle(k true) + handle(k false)", &AGAIN),
    ] {
        accepts(&named(arm, EARLY), types);
        families::conflict(&named(arm, LATE));
        let single = named(arm, "{my x:int=channel::ask(); 0}");
        accepts(&single, &AGAIN);
        families::conflict(&named(
            arm,
            "{my x:int=channel::ask();my b=choice::pick();my y:int=channel::ask(); 0}",
        ));
    }
    let inline = |body: &str| {
        format!(
            "{DEFS}\nour work ()=catch ({body}): choice::pick(),k -> k true + k false\n{CLIENT}"
        )
    };
    accepts(&inline(EARLY), &BARE);
    families::conflict(&inline(LATE));
}

#[test]
fn application_keeps_the_trigger_and_the_order_of_a_closed_helper() {
    for (arm, types, wrapper) in [
        (
            "k true + k false",
            &BARE,
            "'a ['r[choice]] -> ['r] 'a where 'a: Add",
        ),
        (
            "handle(k true) + handle(k false)",
            &AGAIN,
            "'a [choice, 'r] -> ['r] 'a where 'a: Add",
        ),
    ] {
        let wrap = |body| {
            named(arm, body).replace(
                "our work ()=handle",
                "our wrap(a:[choice] _) = handle a\nour work ()=wrap",
            )
        };
        accepts(&wrap(EARLY), &[("wrap", wrapper), types[0], types[1]]);
        families::conflict(&wrap(LATE));
        let helper = |body: &str| {
            named(arm, body).replace(
                &format!("our work ()=handle({body})"),
                &format!("our helper ()={body}\nour work ()=handle(helper())"),
            )
        };
        accepts(&helper(EARLY), &[("helper", BARE[0].1), types[0], types[1]]);
        families::conflict(&helper(LATE));
        let forwarded = |body| {
            named(arm, body).replace(
                "our work ()=handle",
                "my keep x=x\nour work ()=(keep handle)",
            )
        };
        accepts(&forwarded(EARLY), types);
        families::conflict(&forwarded(LATE));
    }
}

#[test]
fn multi_shot_is_per_operation_and_requires_visibility() {
    let src = format!(
        "{DEFS}
    our once: () -> bool
my handle (a:[choice] _) = catch a:
    choice::pick(),k -> k true + k false
    choice::once(),k -> k true
our work ()=handle({LATE})
{CLIENT}"
    );
    families::conflict(&src);
    accepts(&src.replace("b=choice::pick", "b=choice::once"), &BARE);

    for arm in ["k true + k false", "handle(k true) + handle(k false)"] {
        let src = format!(
            "{DEFS}
my handle (a:[choice] _) = catch a: choice::pick(),k -> {arm}
my choose ()=choice::pick()
our work f=handle({{my b=f();my x:int=channel::ask(); 0}})
our run ()=outer(inner(work choose))"
        );
        check(
            &src,
            &[
                ("work", "(() -> ['e] any) -> ['e, channel('a & int)] int"),
                ("run", "() -> [choice] int"),
            ],
        );
        assert_eq!(
            compile(&format!("{src}\ncatch run(): choice::pick(),k -> k true"))
                .run(&mut Vec::new(), 128)
                .unwrap(),
            ["0"]
        );
        for allow in ["choice", "_"] {
            families::conflict(
                &src.replace("work f=", &format!("work (f: () -> [{allow}] bool)=")),
            );
        }
    }
}

#[test]
fn a_resumption_cannot_repeat_its_own_trigger() {
    let call = |arm: &str, expr: &str| {
        format!(
            r#"act channel 'a:
    our ask: () -> 'a
my f(a:[channel _] _) = catch a: channel::ask(),k -> {arm}
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k "s")
our work ()=f({expr})
our run ()=outer(work())"#
        )
    };
    let single = "{my x:int=channel::ask();x}";
    let twice = "{my x:int=channel::ask();my y:int=channel::ask();x+y}";
    for (arm, expected) in [("k 1 + k 2", "3"), ("{my x=k 1;k 2}", "2")] {
        let src = call(arm, single);
        check(
            &src,
            &[("work", "() -> [channel int] int"), ("run", "() -> int")],
        );
        assert_eq!(
            compile(&format!("{src}\nrun ()"))
                .run(&mut Vec::new(), 128)
                .unwrap(),
            [expected]
        );
        families::conflict(&call(arm, twice));
    }
    let src = call("f(k 1) + f(k 2)", twice);
    check(&src, &[("work", "() -> int"), ("run", "() -> int")]);
    assert_eq!(
        compile(&format!("{src}\nrun ()"))
            .run(&mut Vec::new(), 128)
            .unwrap(),
        ["12"]
    );
}
