//! §5.2. A failed guard can already have resumed the action. Its
//! continuation is still available to the next arm and to a forward.
use super::*;

const MORE: &str = "my more(x:[choice] _)=catch x: choice::pick(),k -> more(k true)
more(run())";
const LATE_READ: &str = "{my b=choice::pick();my n:int=channel::ask();b}";
const EARLY_READ: &str = "{my n:int=channel::ask();my b=choice::pick();b}";
const TEST: &str = "choice::pick(),k if k false -> true";
const FALLBACK: &str = "choice::pick(),k -> k true";
const SCHEMES: [(&str, &str); 2] = [
    ("work", "() -> [channel('a & int), choice] bool"),
    ("run", "() -> [choice] bool"),
];

fn search(clauses: &[&str], action: &str) -> String {
    let table = clauses.join("\n    ");
    format!(
        "{DEFS}
my handle(a:[choice] _)=catch a:
    {table}
our work ()=handle({action})
{CLIENT}"
    )
}

fn observed(s: &str, value: &str, log: &str) {
    let mut out = Vec::new();
    let code = compile(&format!("{s}\n{MORE}"));
    assert_eq!(code.run(&mut out, 256).unwrap(), [value], "{s}");
    assert_eq!(out, log.as_bytes(), "{s}");
}

#[test]
fn a_guard_shares_the_suffix_with_another_clause_or_the_forwarded_request() {
    for table in [
        &[TEST][..],
        &[TEST, FALLBACK],
        &[TEST, TEST, "choice::pick(),_ -> true"],
    ] {
        let source = search(table, LATE_READ);
        families::conflict(&source);
        families::conflict(&source.replace(
            "our work ()=handle",
            "my keep f=f\nour work ()=(keep handle)",
        ));
        let traced = source.replace(";b}", ";say n;b}");
        families::conflict(&format!("{traced}\n{MORE}"));
        observed(&traced.replace("k \"s\"", "k 7"), "true", "1\n7\n");
        let early = search(table, EARLY_READ);
        check(&early, &SCHEMES);
        observed(&early, "true", "");
    }
}

#[test]
fn junction_in_a_guard_only_repeats_the_suffix_of_the_resumed_operation() {
    for guard in [
        "choice::pick(),k if k (any [false,true]) -> true",
        "choice::pick(),k if ({my b=any [false,true];k b}) -> true",
    ] {
        let table = [guard, "choice::pick(),_ -> false"];
        let before = search(&table, EARLY_READ);
        check(&before, &SCHEMES);
        observed(
            &before.replace("ask();my b", "ask();say n;my b"),
            "true",
            "1\n",
        );
        let after = search(&table, LATE_READ);
        families::conflict(&after);
        observed(
            &after.replace("k \"s\"", "k 7").replace(";b}", ";say n;b}"),
            "true",
            "1\n7\n",
        );
    }
}

#[test]
fn inline_and_queue_entry_keep_the_order_of_the_trigger() {
    for queue in [false, true] {
        let source = |action| {
            if queue {
                format!(
                    "{DEFS}
my handle(a:[choice] _)=go(a, []) with:
    our go(job:[choice] _,q)=catch job:
        {TEST}
        {FALLBACK}
our work ()=handle({action})
{CLIENT}"
                )
            } else {
                format!(
                    "{DEFS}
our work ()=catch ({action}):
    {TEST}
    {FALLBACK}
{CLIENT}"
                )
            }
        };
        let early = source(EARLY_READ);
        check(&early, &SCHEMES);
        observed(&early, "true", "");
        families::conflict(&source(LATE_READ));
    }
}

#[test]
fn only_another_shot_of_the_same_operation_can_repeat_a_guard_shot() {
    let stop = "choice::pick(),k -> false";
    let single = search(&[TEST, stop], LATE_READ);
    let other = search(&[TEST, "choice::pass(),k -> k true", stop], LATE_READ)
        .replace("our pick:", "our pass: () -> bool\n    our pick:");
    for src in [single, other] {
        check(&src, &SCHEMES);
        observed(&src, "false", "");
    }
    let hidden = format!(
        "{DEFS}
my choose ()=choice::pick()
my handle(a:[choice] _)=catch a:
    {TEST}
    {FALLBACK}
our work f=handle({{my b=f();my n:int=channel::ask();b}})
our run ()=outer(inner(work choose))"
    );
    observed(&hidden, "true", "");
    families::conflict(&hidden.replace("work f=", "work (f:_ -> [choice] _)="));
}

#[test]
fn forwarding_reinstalls_a_failed_effectful_guard_even_without_an_explicit_shot() {
    for k in ["_", "k"] {
        let test = format!("choice::pick(),{k} if {{{READ};false}} -> true");
        let once = search(&[&test], "{my b=choice::pick();b}");
        check(&once, &SCHEMES);
        observed(&once, "true", "");
        let twice = once.replace(";b}", ";my c=choice::pick();b}");
        families::conflict(&twice);
        let traced = twice
            .replace("k \"s\"", "k 7")
            .replace(";false}", ";say y;false}");
        observed(&traced, "true", "1\n7\n");
    }
}

#[test]
fn bodies_are_alternatives_but_guard_reads_add_to_the_selected_body() {
    let read = "choice::pick(),k -> {my x:int=channel::ask();k true}";
    let selected = search(
        &[
            "choice::pick(),k if false -> {my y:int=channel::ask();k false}",
            read,
        ],
        "{my b=choice::pick();b}",
    );
    check(
        &selected,
        &[
            ("work", "() -> [channel('a | 'b & int), choice] bool"),
            SCHEMES[1],
        ],
    );
    observed(&selected, "true", "");
    let attempted = selected.replace("if false", "if {my z:int=channel::ask();false}");
    families::conflict(&attempted);
    let test = "choice::pick(),k if {my y:int=channel::ask();false} -> true";
    families::conflict(&search(&[test, test, FALLBACK], "{my b=choice::pick();b}"));
}
