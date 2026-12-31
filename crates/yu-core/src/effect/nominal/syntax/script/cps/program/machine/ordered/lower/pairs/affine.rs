//! Check every intermediate progression, including unused ones. Its
//! endpoints bound every element even when the stride is negative.
//! Integer division by a constant is allowed only as a final operation.
use super::*;

pub(super) fn series(
    first: i64,
    len: usize,
    code: &Code,
    fields: [Input; 2],
) -> Option<[value::Progression; 2]> {
    let items = Line {
        first,
        step: 1,
        last: first.checked_add(i64::try_from(len.checked_sub(1)?).ok()?)?,
    };
    let mut slots = [None; LIMIT];
    let read = |slots: &[Option<Column>; LIMIT], input| match input {
        Input::Item => Some(Column::Linear(items)),
        Input::Number(n) => Some(Column::Linear(Line {
            first: n,
            last: n,
            step: 0,
        })),
        Input::Result(i) => slots[i],
        _ => None,
    };
    for (i, &(op, a, b)) in code.iter().enumerate() {
        let Column::Linear(x) = read(&slots, a)? else {
            return None;
        };
        let Column::Linear(y) = read(&slots, b)? else {
            return None;
        };
        slots[i] = Some(match op {
            Op::Binary(Arithmetic::Add) => Column::Linear(x.combine(y, i64::checked_add)?),
            Op::Binary(Arithmetic::Sub) => Column::Linear(x.combine(y, i64::checked_sub)?),
            Op::Binary(Arithmetic::Mul) if x.step == 0 => Column::Linear(y.scale(x.first)?),
            Op::Binary(Arithmetic::Mul) if y.step == 0 => Column::Linear(x.scale(y.first)?),
            Op::Division(div) if y.step == 0 => {
                // This also rejects zero and MIN / -1 for an unused result.
                div.checked(x.first, y.first)?;
                div.checked(x.last, y.first)?;
                Column::Divide(x, div, y.first)
            }
            _ => return None,
        });
    }
    let output = |input| {
        let (line, division) = match read(&slots, input)? {
            Column::Linear(x) => (x, None),
            Column::Divide(x, op, d) => (x, Some((op, d))),
        };
        Some(value::Progression {
            first: line.first,
            step: line.step,
            division,
        })
    };
    Some([output(fields[0])?, output(fields[1])?])
}

#[derive(Clone, Copy)]
enum Column {
    Linear(Line),
    Divide(Line, real::IntegerDivision, i64),
}

#[derive(Clone, Copy)]
struct Line {
    first: i64,
    step: i64,
    last: i64,
}

impl Line {
    fn combine(self, other: Self, op: fn(i64, i64) -> Option<i64>) -> Option<Self> {
        Some(Self {
            first: op(self.first, other.first)?,
            step: op(self.step, other.step)?,
            last: op(self.last, other.last)?,
        })
    }

    fn scale(self, k: i64) -> Option<Self> {
        Some(Self {
            first: self.first.checked_mul(k)?,
            step: self.step.checked_mul(k)?,
            last: self.last.checked_mul(k)?,
        })
    }
}

#[cfg(test)]
fn generate(first: i64, len: usize, code: &Code, fields: [Input; 2]) -> Option<Vec<[i64; 2]>> {
    let packed = V::pair_series(series(first, len, code, fields)?, len);
    let value::PairRows::Series(window) = packed.pair_rows()? else {
        return None;
    };
    let rows: Vec<_> = window.iter().collect();
    assert_eq!(packed.integer_pairs()?, rows.as_slice());
    Some(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    use Input::{Item, Number, Result};
    use Op::{Binary, Division};
    use real::IntegerDivision::{Quotient, Remainder};
    use smallvec::smallvec;

    #[test]
    fn signed_endpoints_and_final_divisions_match_each_row() {
        for stride in [-17, 0, 13] {
            for divisor in [-5, -1, 3] {
                let code = smallvec![
                    (Binary(Arithmetic::Mul), Item, Number(stride)),
                    (Binary(Arithmetic::Sub), Number(7), Result(0)),
                    (Division(Quotient), Result(1), Number(divisor)),
                    (Division(Remainder), Result(1), Number(divisor)),
                ];
                let expected: Vec<_> = (-128..=128)
                    .map(|i| {
                        let n = 7 - i * stride;
                        [n / divisor, n % divisor]
                    })
                    .collect();
                assert_eq!(
                    generate(-128, 257, &code, [Result(2), Result(3)]),
                    Some(expected)
                );
            }
        }
        // The distance between valid endpoints may exceed i64::MAX.
        let code = smallvec![(Binary(Arithmetic::Mul), Item, Number(i64::MAX / 4))];
        let rows = generate(-4, 9, &code, [Item, Result(0)]).unwrap();
        assert!(rows.iter().all(|&[i, x]| x == i * (i64::MAX / 4)));
    }

    #[test]
    fn never_skip_a_failing_or_nonlinear_intermediate() {
        for op in [
            (Binary(Arithmetic::Add), Item, Number(i64::MAX)),
            (Binary(Arithmetic::Sub), Item, Number(i64::MAX)),
            (Binary(Arithmetic::Mul), Item, Item),
            (Division(Quotient), Item, Number(0)),
            (Division(Remainder), Number(i64::MIN), Number(-1)),
        ] {
            assert!(generate(-9, 20, &smallvec![op], [Item, Item]).is_none());
        }
    }
}
