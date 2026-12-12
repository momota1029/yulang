use super::*;
use crate::mono::{Entry::*, Value::*};
use Expression::*;
use Statement::*;

fn select(c: &Client, probe: impl FnMut(Entry) -> bool) -> Option<(Vec<Entry>, Scalar)> {
    candidate(c, &mut HashMap::new(), probe)
}

fn int() -> Expression {
    Literal(Num(1.into()))
}
fn flag() -> Expression {
    Literal(Bit(true))
}
fn zero(a: Expression) -> Expression {
    Zero(Box::new(a))
}
fn bind(i: u64, rhs: Expression, body: Expression) -> Expression {
    Bind(i, Box::new(rhs), Box::new(body))
}

fn client(body: Vec<Statement>, result: u64) -> Client {
    Client {
        captured: [(9, Bit(false))].into(),
        body,
        result,
    }
}

const SIGS: [Entry; 8] = [
    IntInt(0),
    IntBool(0),
    BoolInt(0),
    BoolBool(0),
    IntInt(1),
    IntBool(1),
    BoolInt(1),
    BoolBool(1),
];

/// All combinations of the two possible four-bit callee profiles.
/// The reference enumerates the sixteen routes in declaration order.
#[test]
fn first_route_matches_enumeration_on_every_profile_pair() {
    for c in [
        client(vec![Invoke(1, 0, int()), Invoke(2, 1, Var(1))], 2),
        client(
            vec![
                Invoke(1, 0, Var(9)),
                Let(3, Var(1)),
                Invoke(2, 1, zero(Var(3))),
            ],
            1,
        ),
        client(vec![Invoke(9, 0, Var(9)), Invoke(9, 1, Var(9))], 9),
        client(
            vec![
                Invoke(1, 0, flag()),
                Invoke(2, 1, Var(1)),
                Let(3, zero(Var(1))),
            ],
            2,
        ),
        client(
            vec![
                Invoke(1, 0, int()),
                Invoke(2, 1, Var(1)),
                Let(3, zero(Var(2))),
            ],
            1,
        ),
        client(
            vec![
                Invoke(1, 0, int()),
                Invoke(2, 1, Var(1)),
                Let(3, Add(Box::new(Var(1)), Box::new(Var(2)))),
            ],
            3,
        ),
        client(
            vec![
                Invoke(1, 0, int()),
                Let(2, bind(1, Var(1), Var(1))),
                Let(1, int()),
                Invoke(3, 1, Var(2)),
            ],
            3,
        ),
        client(
            vec![
                Invoke(1, 0, int()),
                Let(2, bind(1, flag(), Var(1))),
                Invoke(3, 1, Var(2)),
                Let(4, zero(Var(1))),
            ],
            3,
        ),
        client(
            vec![
                Invoke(1, 0, int()),
                Invoke(2, 1, bind(1, zero(Var(1)), Var(1))),
            ],
            2,
        ),
        client(vec![Invoke(1, 0, Var(8)), Invoke(2, 1, flag())], 2),
        client(vec![Invoke(1, 0, int()), Invoke(2, 1, flag())], 8),
        client(
            vec![
                Invoke(1, 0, int()),
                Let(3, zero(flag())),
                Invoke(2, 1, int()),
            ],
            2,
        ),
    ] {
        for bits in 0..=u8::MAX {
            let offered = |s: Entry| bits & (1 << SIGS.iter().position(|v| *v == s).unwrap()) != 0;
            let expected = SIGS[..4]
                .iter()
                .copied()
                .filter(|&s| offered(s))
                .find_map(|a| {
                    SIGS[4..]
                        .iter()
                        .copied()
                        .filter(|&s| offered(s))
                        .find_map(|b| c.check(&[a, b]).map(|ty| (vec![a, b], ty)))
                });
            let mut seen = [false; 8];
            let actual = select(&c, |s| {
                let i = SIGS.iter().position(|v| *v == s).unwrap();
                assert!(!seen[i]);
                seen[i] = true;
                offered(s)
            });
            assert_eq!(actual, expected, "{bits:08b} on {c:?}");
        }
    }
}

#[test]
fn long_ambiguous_chain_forced_by_last_call_uses_eight_probes() {
    let n = 65_536;
    let mut body = Vec::with_capacity(n + 1);
    body.push(Invoke(1, 0, int()));
    for _ in 1..n {
        body.push(Invoke(1, 0, Var(1)));
    }
    body.push(Invoke(2, 1, Var(1)));
    let mut probes = 0;
    let (route, ty) = select(&client(body, 2), |s| {
        probes += 1;
        matches!(s, IntInt(0) | IntBool(0) | BoolBool(0) | BoolBool(1))
    })
    .unwrap();
    assert_eq!(probes, 8);
    assert_eq!(route.len(), n + 1);
    assert!(route[..n - 1].iter().all(|s| *s == IntInt(0)));
    assert_eq!(&route[n - 1..], &[IntBool(0), BoolBool(1)]);
    assert_eq!(ty, Scalar::Bool);
}

#[test]
fn a_late_requirement_can_force_the_first_of_many_ambiguous_results() {
    let mut body = vec![Invoke(1, 0, int())];
    body.extend((0..128).map(|_| Invoke(2, 0, int())));
    body.push(Invoke(3, 1, Var(1)));
    let (route, _) = select(&client(body, 3), |s| {
        matches!(s, IntInt(0) | IntBool(0) | BoolInt(1))
    })
    .unwrap();
    assert_eq!(route[0], IntBool(0));
    assert!(route[1..129].iter().all(|s| *s == IntInt(0)));
    assert_eq!(route[129], BoolInt(1));
}

#[test]
fn no_calls_still_checks_bindings_and_the_result() {
    let without_calls = |c: &Client| select(c, |_| panic!("unexpected probe"));
    assert_eq!(
        without_calls(&client(vec![], 9)),
        Some((vec![], Scalar::Bool))
    );
    assert!(without_calls(&client(vec![Unknown(8)], 9)).is_none());
    assert!(without_calls(&client(vec![Let(8, Var(7))], 9)).is_none());
}
