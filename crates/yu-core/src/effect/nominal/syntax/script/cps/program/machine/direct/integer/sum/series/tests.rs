use super::*;
use smallvec::smallvec;

#[test]
fn quotient_sums_include_zero_steps_and_exact_boundaries() {
    for n in 0..=17 {
        for a in 0..=17 {
            for b in 0..=17 {
                for m in 1..=17 {
                    let expected = (0..n).map(|i| (a * i + b) / m).sum::<i128>();
                    assert_eq!(floors(n, a, b, m), expected);
                }
            }
        }
    }
}

#[test]
fn signed_progressions_match_checked_steps_in_both_directions() {
    use Arithmetic::*;
    for (test, expected, start, delta, stop) in [
        (Less, true, -190, 5, 92),
        (Less, false, 303, -4, 3),
        (Greater, true, 7, -2, -57),
        (Greater, false, -336, 3, -36),
        (Eq, false, -144, 3, 165),
        (Eq, false, 99, -2, -105),
    ] {
        for scale in [-23, -1, 0, 1, 17] {
            for d in [i64::MIN, -53, -2, -1, 1, 7, 11, i64::MAX] {
                for op in [Quotient, Remainder] {
                    let term = Term {
                        scale,
                        division: Some((op, d)),
                        subtract: true,
                    };
                    let fold = Fold {
                        test,
                        expected,
                        stop,
                        delta,
                        terms: smallvec![Term::INDEX, term],
                    };
                    let (mut i, mut sum, mut n) = (start, -11, 0);
                    while let Some((next, value)) = fold.step(i, sum) {
                        (i, sum, n) = (next, value, n + 1);
                    }
                    assert_eq!(fold.series(start, -11), Some((i, sum, n)));
                }
            }
        }
    }
}

#[test]
fn indeterminate_extent_or_failing_prefix_leaves_the_fold_untouched() {
    let mut fold = Fold {
        test: Arithmetic::Less,
        expected: true,
        stop: 64,
        delta: 1,
        terms: smallvec![Term::INDEX],
    };
    assert_eq!(fold.series(33, 0), None);
    fold.terms.push(Term {
        subtract: true,
        ..Term::INDEX
    });
    assert_eq!(fold.series(0, i64::MAX - 10), None);
    fold.terms.pop();
    fold.terms[0].scale = i64::MAX;
    assert_eq!(fold.series(0, 0), None);
    fold.terms[0] = Term::INDEX;
    fold.stop = i64::MIN + 64;
    for op in [Quotient, Remainder] {
        for d in [0, -1] {
            fold.terms[0].division = Some((op, d));
            assert_eq!(fold.series(i64::MIN, 0), None);
        }
    }
    fold.terms[0].division = Some((Quotient, i64::MIN));
    assert_eq!(fold.series(i64::MIN, 0), Some((fold.stop, 1, 64)));
    fold.stop = i64::MAX;
    fold.delta = 2;
    assert_eq!(fold.extent(i64::MAX - 65), None);
    assert_eq!(fold.extent(0), None);
    fold.test = Arithmetic::Eq;
    fold.expected = false;
    fold.stop = 65;
    assert_eq!(fold.extent(0), None);
    assert_eq!(fold.extent(200), None);
    fold.delta = 0;
    assert_eq!(fold.extent(0), None);
}

#[test]
fn long_progression_keeps_the_logical_iteration_count() {
    let fold = Fold {
        test: Arithmetic::Greater,
        expected: true,
        stop: 0,
        delta: -1,
        terms: smallvec![Term::INDEX],
    };
    assert_eq!(
        fold.series(1_000_000, 0),
        Some((0, 500_000_500_000, 1_000_000))
    );
}
