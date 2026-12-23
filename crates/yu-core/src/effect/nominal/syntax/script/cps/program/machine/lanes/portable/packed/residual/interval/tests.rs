use super::super::canonical;
use super::*;

fn reference(initial: Sum, xs: impl Iterator<Item = f64>) -> Sum {
    xs.fold(initial, |Sum(s, c), x| {
        let next = s + x;
        let mag = |v: f64| if v < 0.0 { -v } else { v };
        let error = if mag(s) > mag(x) {
            (s - next) + x
        } else {
            (x - next) + s
        };
        Sum(canonical(next), canonical(c + error))
    })
}

fn bits(Sum(s, c): Sum) -> [u64; 2] {
    [s, c].map(|v| canonical(v).to_bits())
}

fn compare(initial: Sum, xs: &[i64]) -> usize {
    let wanted = bits(reference(initial, xs.iter().map(|&x| real(x))));
    let input = |x, _| x;
    let (got, n) = run::<true>(initial, xs, xs, None, input);
    assert_eq!(bits(got), wanted);
    let (portable, m) = blocks::<true>(initial, xs, xs, None, input);
    assert_eq!(bits(portable), wanted);
    assert_eq!(m, n);
    // An ordinary fold only observes the high component. It may
    // accept blocks where it could not also reconstruct the low one.
    for (plain, _) in [
        run::<false>(initial, xs, xs, None, input),
        blocks::<false>(initial, xs, xs, None, input),
    ] {
        assert_eq!(bits(plain)[0], wanted[0]);
    }
    n
}

#[test]
fn strict_cells_agree_on_both_signs_across_the_supported_exponents() {
    let mut word = 2147483647u64;
    let mut accepted = 0;
    for exponent in 89..2046u64 {
        let base = f64::from_bits(exponent << 52);
        let mut xs = [0; ROWS];
        for x in &mut xs {
            word = word.wrapping_mul(6364136223846793005).wrapping_add(1);
            let exp = exponent - 12 - word % 25;
            *x = ((word & 0x800f_ffff_ffff_ffff) | (exp << 52)) as i64;
        }
        for sign in [1.0, -1.0] {
            let initial = Sum(sign * (base * 1.5).next_up(), -base * f64::EPSILON);
            accepted += compare(initial, &xs);
        }
    }
    assert!(accepted > 3800 * ROWS);
}

#[test]
fn the_low_grid_tracks_partial_sums_across_a_power_of_two() {
    for exponent in [99u64, 212, 728, 1023, 1440, 1980, 2045] {
        let base = f64::from_bits(exponent << 52);
        let unit = base * f64::EPSILON;
        let seed = 64.0 * unit;
        // The bound is now exactly 128 units. One increment at the
        // seed is half a tick on that new grid, two are a full tick.
        for sign in [-1.0, 1.0] {
            let xs = std::array::from_fn::<_, ROWS, _>(|i| {
                let x = sign * (128.25 + (i % 23) as f64) * unit;
                x.next_up().to_bits() as i64
            });
            let check = |c: f64| compare(Sum(sign * 1.5 * base, sign * c), &xs);
            assert_eq!(check(seed), ROWS);
            assert_eq!(check(seed.next_up()), 0);
            assert_eq!(check(seed.next_up().next_up()), ROWS);
            assert_eq!(check((2.0 * seed).next_up()), ROWS);
            assert_eq!(check(3.0 * seed), 0); // input smaller than the new grid's lower edge
        }
    }
}

#[test]
fn ties_grid_changes_and_inexact_corrections_replay_from_the_original_seed() {
    let start = Sum(1.5f64.next_up(), -0.0);
    let mut xs = [0; ROWS];
    xs[0] = 0.125f64.to_bits() as i64;
    assert_eq!(compare(start, &xs), ROWS);
    let tie = 0.125 + f64::EPSILON * 0.5;
    for value in [
        tie.next_up(),
        tie.next_down(),
        -tie.next_up(),
        -tie.next_down(),
    ] {
        xs[0] = value.to_bits() as i64;
        assert_eq!(compare(start, &xs), ROWS);
    }
    for value in [
        tie,
        -tie,
        0.5,
        -0.5,
        f64::from_bits(1),
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::MAX,
        f64::from_bits(0xfff0_0000_0000_0012),
    ] {
        xs[0] = value.to_bits() as i64;
        assert_eq!(compare(start, &xs), 0);
    }
    xs.fill((-0.0f64).to_bits() as i64);
    assert_eq!(compare(start, &xs), ROWS);
    for s in [0.0, -0.0, 2.0, f64::MIN_POSITIVE, f64::MAX, f64::NAN] {
        assert_eq!(compare(Sum(s, -0.0), &xs), 0);
    }
    for c in [f64::from_bits(1), -1.0, f64::INFINITY, f64::NAN] {
        assert_eq!(compare(Sum(-1.25, c), &xs), 0);
    }
}

#[test]
fn products_round_once_before_the_update_in_blocks_and_tails() {
    let a = (1..=8193)
        .map(|i| (1.0 / i as f64).to_bits() as i64)
        .collect::<Vec<_>>();
    let mut b = (1..=8193)
        .map(|i| ((i + 1) as f64 / i as f64).to_bits() as i64)
        .collect::<Vec<_>>();
    for i in (3 * ROWS..12 * ROWS).step_by(ROWS) {
        b[i] = 1.0e-180f64.to_bits() as i64;
    }
    for n in [1, ROWS - 1, ROWS, ROWS + 1, 256, 1023, 8193] {
        let initial = Sum(0.0, 0.0);
        let (got, accepted) = run::<true>(initial, &a[..n], &b[..n], None, |x, y| x * y);
        let wanted = reference(initial, (0..n).map(|i| real(a[i]) * real(b[i])));
        assert_eq!(bits(got), bits(wanted));
        if n > 4096 {
            assert!(accepted > 2048 && accepted < n - 9 * ROWS);
        }
    }
}

#[test]
fn a_zero_run_preserves_both_signs_and_checks_every_term() {
    let mut xs: Block = std::array::from_fn(|i| if i % 3 == 0 { 0 } else { i64::MIN });
    for high in [0.0, -0.0] {
        for low in [0.0, -0.0, -1.0, f64::from_bits(1), f64::INFINITY, f64::NAN] {
            compare(Sum(high, low), &xs);
        }
    }
    for last in [1.0, -1.0, f64::from_bits(1), f64::INFINITY, f64::NAN] {
        xs[ROWS - 1] = last.to_bits() as i64;
        compare(Sum(0.0, -0.0), &xs);
    }
    // A zero factor does not prove a zero product.
    let zeros = [0; ROWS];
    let (got, _) = run::<true>(Sum(0.0, -0.0), &xs, &zeros, None, |x, y| x * y);
    assert!(got.0.is_nan() && got.1.is_nan());
}

#[test]
fn a_shared_sign_with_zeros_still_requires_a_representable_correction() {
    let initial = Sum(1.5, 0.0);
    let mut xs = [0; ROWS];
    for x in xs.iter_mut().step_by(2) {
        *x = (1.0f64 / 2001.0).to_bits() as i64;
    }
    for (value, rows) in [(0.0, ROWS), (f64::from_bits(1), 0)] {
        xs[0] = value.to_bits() as i64;
        let (got, n) = run::<true>(initial, &xs, &xs, Some(0.0), |x, _| x);
        assert_eq!(
            bits(got),
            bits(reference(initial, xs.into_iter().map(real)))
        );
        assert_eq!(n, rows);
    }
}

#[test]
fn either_sign_can_share_the_distance_but_still_checks_midpoints() {
    for sign in [-1.0, 1.0] {
        let initial = Sum(1.5f64.next_up(), -0.0);
        let mut xs = [0; ROWS];
        for (i, x) in xs.iter_mut().enumerate() {
            *x = (sign / (1025 + 2 * i) as f64).to_bits() as i64;
        }
        let check = |xs: &Block, count| {
            let wanted = bits(reference(initial, xs.iter().map(|&x| real(x))));
            let plain = |x, _| x;
            for floor in [None, Some(0.0), Some(2.0f64.powi(-12))] {
                for (s, n) in [
                    run::<true>(initial, xs, xs, floor, plain),
                    blocks::<true>(initial, xs, xs, floor, plain),
                ] {
                    assert_eq!(bits(s), wanted);
                    assert_eq!(n, count);
                }
            }
        };
        check(&xs, ROWS);
        xs[ROWS / 2] = (sign * (0.125 + f64::EPSILON * 0.5)).to_bits() as i64;
        check(&xs, 0);
        xs[ROWS / 2] = (sign * 0.5f64).to_bits() as i64;
        check(&xs, 0);
    }
}
