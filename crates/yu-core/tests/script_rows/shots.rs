//! §5.3. Continuation use is distinct from forwarding the same action.
use super::*;
#[path = "shots/guards.rs"]
mod guards;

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

const PICK: &str = "{my x=choice::pick();0}";
const TWICE: &str = "{my x=choice::pick();my y=choice::pick();0}";
const READ: &str = "my y:int=channel::ask()";

#[test]
fn entering_an_arm_and_copying_its_continuation_are_independent() {
    for (shots, types) in [
        ("handle(k true)", &AGAIN),
        ("handle(k true) + handle(k false)", &AGAIN),
        ("k true + handle(k false)", &BARE),
        ("handle(k true) + k false", &BARE),
    ] {
        let arm = format!("{{{READ};{shots}}}");
        accepts(&named(&arm, "0"), &AGAIN);
        accepts(&named(&arm, PICK), types);
        accepts(
            &named(
                &arm,
                "{my b=if true: choice::pick() else: choice::pick();0}",
            ),
            types,
        );
        families::conflict(&named(&arm, TWICE));
        families::conflict(&named(&arm, LATE));
        families::conflict(&named(
            &format!("{{my z:int=channel::ask();{READ};{shots}}}"),
            PICK,
        ));
    }
    let after = format!("{{my v=handle(k true);{READ};v+handle(k false)}}");
    accepts(&named(&after, PICK), &AGAIN);
    families::conflict(&named(&after, TWICE));
    // Both bare shots leave the next pick to an enclosing handler.
    check(
        &named(&format!("{{{READ};k true + k false}}"), TWICE),
        &BARE,
    );
}

#[test]
fn generalization_keeps_the_number_of_monomorphic_triggers() {
    for shots in ["handle(k true)", "handle(k true) + handle(k false)"] {
        let arm = format!("{{{READ};{shots}}}");
        for (defs, call) in [
            ("my keep x=x", "(keep handle)"),
            ("my wrap (a:[choice] _) = handle a", "wrap"),
        ] {
            let source = |body| {
                named(&arm, body)
                    .replace("our work ()=handle", &format!("{defs}\nour work ()={call}"))
            };
            accepts(&source(PICK), &AGAIN);
            families::conflict(&source(TWICE));
        }
        let helper = |body: &str| {
            named(&arm, "helper()").replace("our work", &format!("my helper ()={body}\nour work"))
        };
        accepts(&helper(PICK), &AGAIN);
        families::conflict(&helper(TWICE));
    }
}

#[test]
fn dispatch_chooses_one_body_but_a_later_dispatch_can_choose_another() {
    let source = format!(
        "{DEFS}
    our skip: () -> bool
my handle (a:[choice] _) = catch a:
    choice::pick(),k -> {{{READ};handle(k true) + handle(k false)}}
    choice::skip(),k -> {{{READ};handle(k false)}}
our work ()=handle({PICK})
{CLIENT}"
    );
    accepts(
        &source,
        &[("work", "() -> [channel('a | 'b & int)] int"), AGAIN[1]],
    );
    families::conflict(&source.replace(PICK, "{my x=choice::pick();my z=choice::skip();0}"));
}

#[test]
fn one_handlers_arms_can_trigger_another_handlers_arms() {
    let source = format!(
        "{DEFS}
act other:
    our next: () -> bool
my more(a:[other] _)=catch a: other::next(),k -> {{my b=choice::pick();more(k b)}}
my handle(a:[choice] _)=catch a: choice::pick(),k -> {{{READ};handle(k true)}}
our work ()=handle(more({{my b=other::next();0}}))
{CLIENT}"
    );
    accepts(&source, &AGAIN);
    families::conflict(&source.replace(";0}", ";my c=other::next();0}"));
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
