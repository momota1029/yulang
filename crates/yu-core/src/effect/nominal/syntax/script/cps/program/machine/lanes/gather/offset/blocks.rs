//! Each subscript step is evaluated for a block of range items, using
//! the same temporary columns and overflow checks as the consumer.
use super::super::{Kind, gather, portable};
use super::{Expression, IntegerDivision, Op};

impl Expression {
    pub(in super::super) fn gather(
        &mut self,
        scratch: &mut portable::Workspace,
        lo: i64,
        n: usize,
        xs: &[i64],
        mut positions: Option<&mut Vec<i64>>,
    ) -> Option<(usize, Vec<i64>)> {
        let last = lo.checked_add(i64::try_from(n.checked_sub(1)?).ok()?)?;
        // This first evaluation also computes every invariant slot. Each
        // instruction defines a fresh result after both its operands.
        let first = usize::try_from(self.eval(lo)?).ok()?;
        xs.get(first)?;
        let mut changed = 1u64 << self.item;
        let mut needed = 0u64;
        for &step in &self.steps {
            let (d, a, b) = match step {
                Op::Binary(d, _, a, b) | Op::DivideInt(d, _, a, b) if d > a && d > b => (d, a, b),
                _ => return None,
            };
            let inputs = (1 << a) | (1 << b);
            if inputs & changed != 0 {
                changed |= 1 << d;
                needed |= inputs;
            }
        }
        let width = portable::WIDTH;
        let columns = scratch.prepare_columns(usize::from(self.index) + 1);
        let mut constants = needed & !changed;
        while constants != 0 {
            let k = constants.trailing_zeros() as usize;
            columns[k].fill(self.slots[k]);
            constants &= constants - 1;
        }
        let mut data = Vec::new();
        data.try_reserve_exact(n).ok()?;
        for start in (0..n).step_by(width) {
            let len = width.min(n - start);
            let items = &mut columns[self.item as usize];
            let begin = lo + start as i64;
            for (j, x) in items[..len].iter_mut().enumerate() {
                *x = begin + j as i64;
            }
            // Padding repeats a known input and never participates in a
            // lookup. Do not evaluate an extra lane beyond i64::MAX.
            items[len..].fill(last);
            for &step in &self.steps {
                match step {
                    Op::Binary(d, op, x, y) if changed & (1 << d) != 0 => {
                        let (inputs, out) = columns.split_at_mut(d as usize);
                        portable::binary(
                            &inputs[x as usize],
                            &inputs[y as usize],
                            &mut out[0],
                            Kind::Int,
                            op,
                            false,
                        )?;
                    }
                    Op::DivideInt(d, op, x, y) if changed & (1 << d) != 0 => {
                        let (inputs, out) = columns.split_at_mut(d as usize);
                        let a = &inputs[x as usize];
                        let b = &inputs[y as usize];
                        if changed & (1 << y) == 0 && b[0] > 0 && (b[0] as u64).is_power_of_two() {
                            power(op, b[0], a, &mut out[0]);
                        } else {
                            for ((z, &x), &y) in out[0].iter_mut().zip(a).zip(b) {
                                *z = op.checked(x, y)?;
                            }
                        }
                    }
                    _ => (),
                }
            }
            let ids = &columns[self.index as usize][..len];
            if let Some(saved) = &mut positions {
                saved.extend_from_slice(ids);
            }
            gather(&mut data, ids, |i| {
                xs.get(usize::try_from(i).ok()?).copied()
            })?;
        }
        Some((first, data))
    }
}

// For a positive power of two, an arithmetic shift rounds down.
// Adding the low-bit mask to negative inputs rounds toward zero
// instead. The bias cannot overflow for a negative signed input.
fn power(op: IntegerDivision, divisor: i64, input: &[i64], out: &mut [i64]) {
    let shift = divisor.trailing_zeros();
    let mask = divisor - 1;
    match op {
        IntegerDivision::Quotient => {
            for (z, &x) in out.iter_mut().zip(input) {
                *z = (x + ((x >> 63) & mask)) >> shift;
            }
        }
        IntegerDivision::Remainder => {
            for (z, &x) in out.iter_mut().zip(input) {
                let bias = (x >> 63) & mask;
                *z = ((x + bias) & mask) - bias;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::recursive::branch::Arithmetic;
    use smallvec::smallvec;

    #[test]
    fn shifts_match_signed_division_and_remainder_at_every_width() {
        for shift in 0..=62 {
            let d = 1i64 << shift;
            let input = [
                i64::MIN,
                i64::MIN + 1,
                -d - 1,
                -d,
                1 - d,
                -1,
                0,
                1,
                d - 1,
                d,
                d + 1,
                i64::MAX,
            ];
            for op in [IntegerDivision::Quotient, IntegerDivision::Remainder] {
                let mut out = [0; 12];
                power(op, d, &input, &mut out);
                assert_eq!(out, input.map(|x| op.checked(x, d).unwrap()));
            }
        }
    }

    #[test]
    fn scratch_handles_partial_columns_and_does_not_reuse_constants() {
        let mut scratch = portable::Workspace::default();
        // Index = ((item % divisor) + divisor) % divisor. The divisor
        // itself is an invariant expression, different for each call.
        let mut expr = Expression {
            item: 0,
            index: 6,
            slots: [0; super::super::SLOTS],
            steps: smallvec![
                Op::Binary(3, Arithmetic::Mul, 1, 2),
                Op::DivideInt(4, IntegerDivision::Remainder, 0, 3),
                Op::Binary(5, Arithmetic::Add, 4, 3),
                Op::DivideInt(6, IntegerDivision::Remainder, 5, 3),
            ],
        };
        let values = (0..128).map(|i| 71 - i * i).collect::<Vec<_>>();
        expr.slots[1] = 2;
        for d in [32, 55, 64, 1] {
            expr.slots[2] = d;
            for n in [128, 129, 255, 256, 257, 527] {
                for lo in [i64::MIN, -170, i64::MAX - n as i64 + 1] {
                    let (first, mapped) = expr.gather(&mut scratch, lo, n, &values, None).unwrap();
                    let expected = (0..n)
                        .map(|i| values[(lo + i as i64).rem_euclid(d * 2) as usize])
                        .collect::<Vec<_>>();
                    assert_eq!(mapped, expected);
                    assert_eq!(values[first], expected[0]);
                }
            }
        }
        expr.slots[2] = 0;
        assert!(expr.gather(&mut scratch, 0, 129, &values, None).is_none());
        expr.slots[2] = i64::MAX;
        assert!(expr.gather(&mut scratch, 0, 129, &values, None).is_none());
    }

    #[test]
    fn late_failures_discard_private_results() {
        let mut scratch = portable::Workspace::default();
        let mut expr = Expression {
            item: 0,
            index: 4,
            slots: [0; super::super::SLOTS],
            steps: smallvec![
                Op::Binary(3, Arithmetic::Sub, 0, 1),
                Op::DivideInt(4, IntegerDivision::Quotient, 2, 3),
            ],
        };
        let xs = [42; 256];
        expr.slots[1] = 300;
        assert!(expr.gather(&mut scratch, 0, 300, &xs, None).is_some());
        assert!(expr.gather(&mut scratch, 0, 301, &xs, None).is_none());
        expr.steps[0] = Op::Binary(3, Arithmetic::Add, 0, 1);
        expr.slots[1] = i64::MAX - 256;
        assert!(expr.gather(&mut scratch, 0, 257, &xs, None).is_some());
        assert!(expr.gather(&mut scratch, 0, 258, &xs, None).is_none());
        expr.steps[1] = Op::Binary(4, Arithmetic::Sub, 3, 1);
        assert!(expr.gather(&mut scratch, 0, 257, &xs, None).is_none());
        expr.slots[1] = 0;
        assert!(expr.gather(&mut scratch, -1, 256, &xs, None).is_none());
        assert!(
            expr.gather(&mut scratch, i64::MAX - 1, 256, &xs, None)
                .is_none()
        );
    }
}
