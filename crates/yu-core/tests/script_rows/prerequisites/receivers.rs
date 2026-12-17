//! RoleReceiver. A scalar input is a set of variables plus a lower bound.
use super::division::{EFFECTS, VALUES};
use super::*;

#[test]
fn a_concrete_branch_survives_two_rounds_of_generalization() {
    let source = format!(
        "{VALUES}
my g y=(if true: 1 else: y).f
our p x=g x
our read ()=(p 1,p (1 / 2),p 1.0)
read ()"
    );
    check(
        &source,
        &[
            ("p", "'a -> 'b where ('a | int): F(v = 'b)"),
            ("read", "() -> (bool, str, int)"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(true, \"rat\", 99)"]
    );
}

#[test]
fn reopen_a_pending_division_alongside_a_fixed_sibling() {
    let source = format!(
        "{EFFECTS}
our p x=(if true: 1 else: x / 2).f
our halves ()=p 1
our decimals ()=p 1.0
(catch halves (): log::get(), k -> k 36, decimals ())"
    );
    check(
        &source,
        &[
            (
                "p",
                "'a -> ['e] 'b where ('c | int): F(v = 'b, e = 'e), ('a | int): Div(out = 'c)",
            ),
            ("halves", "() -> [log] int"),
            ("decimals", "() -> int"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(36, 99)"]
    );
}

#[test]
fn a_receiver_cannot_widen_other_occurrences_of_its_argument() {
    let source = format!(
        "{VALUES}
our p x=((if true: x else: 1.0).f,x)
our read ()=p 1
read ()"
    );
    check(
        &source,
        &[
            ("p", "'a -> ('b, 'a) where ('a | float): F(v = 'b)"),
            ("read", "() -> (int, int)"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(99, 1)"]
    );
}

#[test]
fn a_missing_dictionary_is_reported_for_the_wider_key() {
    let prefix = VALUES.split_once("impl F float").unwrap().0;
    let source = format!(
        "{prefix}
my p x=(if true: x else: 1.0).f
our read ()=p 1"
    );
    assert!(matches!(reject(source),
        Cause::MissingImpl { method, receiver } if method == "f" && receiver == "float"));
}
