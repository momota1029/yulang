//! §4b.3. BlockQR.blocks_eq permits batching across input rows but
//! keeps their order. The first p columns carry the triangular factor.
use super::{Exit, List, Slot, float::canonical, size, width};

pub(super) fn run(
    state_widths: &List,
    state: &List,
    widths: &List,
    input: &List,
) -> Option<Exit<Slot>> {
    let p = state_widths.len();
    let w = width(state_widths)?;
    if w < p
        || (p == 0 && widths.len() != 0)
        || !state_widths
            .slice()
            .iter()
            .chain(widths.slice())
            .all(|x| size(x) == Some(w))
    {
        return Some(Exit::Abort("incompatible QR dimensions".into()));
    }
    if p.checked_mul(w)? != state.len() || widths.len().checked_mul(w)? != input.len() {
        return None;
    }
    if p == 0 {
        return Some(Exit::Return(Slot::List(List::default())));
    }
    // Take one private factor per block, even when the input is an
    // alias of the factor or a continuation can still observe it.
    let mut factor = state.as_floats()?.into_owned();
    for (i, row) in factor.chunks_exact_mut(w).enumerate() {
        row[..i].fill(0.0);
    }
    // Flattening a batch of concatenated rows already produced private
    // scratch space. An existing packed slice may still have live aliases.
    match input.as_floats()? {
        std::borrow::Cow::Owned(mut values) => {
            for row in values.chunks_exact_mut(w) {
                insert(&mut factor, row);
            }
        }
        std::borrow::Cow::Borrowed(values) => {
            let mut scratch = vec![0.0; w];
            for row in values.chunks_exact(w) {
                scratch.copy_from_slice(row);
                insert(&mut factor, &mut scratch);
            }
        }
    }
    Some(Exit::Return(Slot::List(List::floats(factor))))
}

fn insert(factor: &mut [f64], row: &mut [f64]) {
    for (i, pivot) in factor.chunks_exact_mut(row.len()).enumerate() {
        let (c, s) = rotation(pivot[i], row[i]);
        // BlockQR.update_eq. Only the pivot's top result remains live.
        pivot[i] = canonical(c * pivot[i] + s * row[i]);
        for (x, y) in pivot[i + 1..].iter_mut().zip(&mut row[i + 1..]) {
            let (a, b) = (*x, *y);
            *x = canonical(c * a + s * b);
            *y = canonical(c * b - s * a);
        }
    }
}

fn rotation(x: f64, y: f64) -> (f64, f64) {
    // Keep the comparisons, six Newton steps and rounded operations
    // of the scalar script. In particular, max and hypot differ on NaNs.
    let magnitude = |a: f64| if a < 0.0 { 0.0 - a } else { a };
    let (ax, ay) = (magnitude(x), magnitude(y));
    let scale = if ax > ay { ax } else { ay };
    if scale == 0.0 {
        return (1.0, 0.0);
    }
    let (a, b) = (x / scale, y / scale);
    let t = a * a + b * b;
    let mut h = 1.5;
    for _ in 0..6 {
        h = (h + t / h) * 0.5;
    }
    let r = scale * h;
    if r == 0.0 { (1.0, 0.0) } else { (x / r, y / r) }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn update(p: usize, w: usize, state: &List, rows: &[f64]) -> List {
        let shape = |n| List::ints(vec![w as i64; n]);
        let Some(Exit::Return(Slot::List(out))) = run(
            &shape(p),
            state,
            &shape(rows.len() / w),
            &List::floats(rows.to_vec()),
        ) else {
            panic!("valid QR dimensions")
        };
        out
    }

    fn bits(row: &List) -> Vec<u64> {
        row.as_floats()
            .unwrap()
            .iter()
            .map(|x| x.to_bits())
            .collect()
    }

    // Compare with the old VM rotation on *every* column. Keep its
    // discarded lower entries live until the final comparison.
    fn check(p: usize, w: usize, state: Vec<f64>, rows: &[f64]) {
        let mut full: Vec<_> = state
            .chunks_exact(w)
            .map(|r| List::floats(r.to_vec()))
            .collect();
        for input in rows.chunks_exact(w) {
            let mut row = List::floats(input.to_vec());
            for (i, pivot) in full.iter_mut().enumerate() {
                let (c, s) = rotation(pivot.as_floats().unwrap()[i], row.as_floats().unwrap()[i]);
                [*pivot, row] = pivot.rotate(&row, c, s).unwrap();
            }
        }
        let mut expected = vec![];
        for (i, x) in full.iter().enumerate() {
            let mut row = bits(x);
            row[..i].fill(0.0_f64.to_bits());
            expected.extend(row);
        }
        let r = List::floats(state);
        assert_eq!(bits(&update(p, w, &r, rows)), expected);
        let mut split = r;
        for block in rows.chunks(3 * w) {
            split = update(p, w, &split, block);
        }
        assert_eq!(bits(&split), expected);
    }

    #[test]
    fn partitions_and_live_suffixes_match_full_rotations_bit_for_bit() {
        for p in [1, 2, 3, 17] {
            for w in p..=p + 2 {
                let data = |n| {
                    (0..n * w)
                        .map(|i| ((i * 31 % 67) as f64 - 32.0) / 7.0)
                        .collect::<Vec<_>>()
                };
                check(p, w, data(p), &data(11));
            }
        }
        for a in [
            0.0,
            -0.0,
            f64::from_bits(1),
            1e-200,
            1e200,
            f64::MAX,
            f64::INFINITY,
            f64::NAN,
        ] {
            check(
                2,
                3,
                vec![a, -0.0, -a, f64::NAN, 1.0, 2.0],
                &[-a, 0.0, -3.0, 1.0, 2.0, a],
            );
        }
    }
}
