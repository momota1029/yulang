use super::super::Cursor;
use super::*;

fn step(i: usize) -> Action {
    Action::Step {
        emit: Some(i),
        advance: [i == 0, i == 1],
    }
}

#[test]
fn ordered_steps_match_all_paths_even_on_overlapping_unsorted_slices() {
    let values = [i64::MAX, -1, -1, i64::MIN, 2, 2, 0];
    for pair in [[0, 0, 1], [0, 1, 1], [1, 1, 0], [1, 0, 0]] {
        for i in 0..4 {
            let plan = Plan {
                pair: pair.map(step),
                single: [0, 1].map(|j| {
                    if (1 << j) & i == 0 {
                        step(j)
                    } else {
                        Action::Finish(Some(j))
                    }
                }),
                done: Action::Finish(None),
            };
            let choice = Choice::read(&plan).unwrap();
            for x in 0..=values.len() {
                for y in 0..=values.len() {
                    let (a, b) = (&values[..x], &values[y..]);
                    let mut slow = vec![2, -1];
                    let mut fast = slow.clone();
                    plan.append([Cursor::words(a), Cursor::words(b)], &mut slow)
                        .unwrap();
                    choice.append(a, b, &mut fast);
                    assert_eq!(slow, fast);
                }
            }
        }
    }
}

#[test]
fn reject_missing_values_unmatched_steps_and_partial_suffixes() {
    let make = || Plan {
        pair: [step(0), step(0), step(1)],
        single: [step(0), Action::Finish(Some(1))],
        done: Action::Finish(None),
    };
    for bad in [
        Action::Step {
            emit: None,
            advance: [true, false],
        },
        Action::Step {
            emit: Some(0),
            advance: [false, true],
        },
        Action::Step {
            emit: Some(1),
            advance: [true, true],
        },
        Action::Finish(None),
    ] {
        for i in 0..3 {
            let mut plan = make();
            plan.pair[i] = bad;
            assert!(Choice::read(&plan).is_none());
        }
    }
    let mut plan = make();
    plan.done = step(0);
    assert!(Choice::read(&plan).is_none());
    for i in 0..2 {
        let mut plan = make();
        plan.single[i] = Action::Finish(Some(1 - i));
        assert!(Choice::read(&plan).is_none());
    }
}
