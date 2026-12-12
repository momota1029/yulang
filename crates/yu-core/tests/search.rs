use yu_core::mono::Entry::{self, BoolBool, BoolInt, IntBool, IntInt};
use yu_core::mono::search::first;

#[test]
fn no_calls_still_checks_the_client() {
    assert_eq!(
        first(&[], |_| unreachable!(), |r| Some(r.len())),
        Some((vec![], 0))
    );
    assert_eq!(first(&[], |_| unreachable!(), |_| None::<()>), None);
}

#[test]
fn independent_instantiations_and_shared_capture() {
    // The two identity calls in Fresh.Audit's Link.Tests.pair.
    // A capture shared between them rules out the mixed route.
    for shared in [false, true] {
        let mut attempts = 0;
        let mut tests = 0;
        let result = first(
            &[0, 0],
            |prefix| {
                tests += 1;
                matches!(prefix, [IntInt(0)] | [BoolBool(0)])
            },
            |route| {
                attempts += 1;
                (!shared && route == [BoolBool(0), IntInt(0)]).then_some(7)
            },
        );
        assert_eq!(tests, 4); // Lean also counts its root shortcut.
        if shared {
            assert_eq!(result, None);
            assert_eq!(attempts, 8);
        } else {
            assert_eq!(result, Some((vec![BoolBool(0), IntInt(0)], 7)));
            assert_eq!(attempts, 5);
        }
    }
}

#[test]
fn pruning_preserves_the_first_witness_in_full_order() {
    let choices = |i| [IntInt(i), IntBool(i), BoolInt(i), BoolBool(i)];
    let order = choices(7)
        .into_iter()
        .flat_map(|a| choices(1).map(|b| [a, b]))
        .collect::<Vec<_>>();
    for mask in 0u16..=u16::MAX {
        let feasible = |route: &[Entry]| {
            order
                .iter()
                .enumerate()
                .any(|(i, r)| mask & (1 << i) != 0 && r.starts_with(route))
        };
        let expected = order
            .iter()
            .enumerate()
            .find(|(i, _)| mask & (1 << i) != 0)
            .map(|(i, r)| (r.to_vec(), i));
        let actual = first(&[7, 1], feasible, |route| {
            order
                .iter()
                .enumerate()
                .position(|(i, r)| mask & (1 << i) != 0 && r == route)
        });
        assert_eq!(actual, expected);
    }
}

#[test]
fn first_hit_uses_one_leaf_without_recursive_descent() {
    let calls = vec![42; 100_000];
    let mut attempts = 0;
    let mut tests = 0;
    let (route, ()) = first(
        &calls,
        |r| {
            tests += 1;
            assert_eq!(r.len(), tests);
            true
        },
        |_| {
            attempts += 1;
            Some(())
        },
    )
    .unwrap();
    assert_eq!(attempts, 1);
    assert_eq!(tests + 1, calls.len());
    assert_eq!(route, vec![IntInt(42); calls.len()]);
}
