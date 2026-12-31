//! Ordered reductions keep the original row order and a private accumulator.
//! Only the row's offset is compiled. Division is applied to the updated
//! accumulator, and a choice reads the actual arguments of its single phi.
use super::super::{choice::Test, value::PairRows};
use super::*;

impl Block {
    pub(in super::super::super) fn reduce_series(
        &self,
        rows: PairRows<'_>,
        values: &[i64],
        seed: i64,
    ) -> Option<i64> {
        let (PairRows::Series(window), Sink::One(acc)) = (rows, &self.sink) else {
            return None;
        };
        let len = rows.len();
        let fields = window.fields();
        if let Body::Linear(steps) = &self.body
            && !matches!(steps.last()?.op, Binary::Divide(_))
        {
            return self.sum(fields, len, values, seed);
        }
        if !(1..=lanes::MAX_CELLS).contains(&len) {
            return None;
        }
        let n = len as i64;
        // The closed sum can reverse a progression. For these updates use
        // the actual two row fields, even for signed or divided columns.
        let mut variables = [Form::default(); 2];
        for (j, field) in fields.into_iter().enumerate() {
            variables[j].bound = bound(field, n)?;
            variables[j].offset[j + 1] = Wrapping(1);
        }
        let mut inputs = Inputs {
            acc: *acc,
            pair: self.pair,
            rows: variables,
            values,
            predicate: None,
        };
        match &self.body {
            Body::Linear(steps) => {
                let (last, prefix) = steps.split_last()?;
                let Binary::Divide(op) = last.op else {
                    return None;
                };
                // Only a uniform divisor can be bound before the first row.
                if last.dst != *acc || prefix.iter().any(|s| s.dst == last.y) {
                    return None;
                }
                let Operand::Uniform(d) = inputs.operand(last.y)? else {
                    return None;
                };
                if d == 0 {
                    return None;
                }
                let numerator = inputs.change(prefix, last.x)?;
                check(n, seed, numerator.delta.bound, numerator.peak)?;
                let offset = numerator.delta.offset;
                let add = |s: i64, row| s.wrapping_add(evaluate(offset, row));
                // The strict magnitude bound also excludes MIN / -1.
                Some(match op {
                    IntegerDivision::Quotient => window.iter().fold(seed, |s, r| add(s, r) / d),
                    IntegerDivision::Remainder => window.iter().fold(seed, |s, r| add(s, r) % d),
                })
            }
            Body::Conditional(choice) => {
                let &[(dst, a, b)] = choice.params.as_slice() else {
                    return None;
                };
                if dst != *acc {
                    return None;
                }
                inputs.predicate = Some(choice.predicate);
                let (x, y) = match choice.test {
                    Test::Less(x, y) | Test::Equal(x, y) => {
                        (inputs.operand(x)?, inputs.operand(y)?)
                    }
                };
                let yes = inputs.change(&choice.yes, a)?;
                let no = inputs.change(&choice.no, b)?;
                // Either edge can follow an arbitrary mix of earlier edges.
                // Checking each edge against its own growth is insufficient.
                check(
                    n,
                    seed,
                    yes.delta.bound.max(no.delta.bound),
                    yes.peak.max(no.peak),
                )?;
                let offsets = [no.delta.offset, yes.delta.offset];
                Some(window.iter().fold(seed, |s, row| {
                    let (a, b) = (x.get(row), y.get(row));
                    let take = match choice.test {
                        Test::Less(..) => a < b,
                        Test::Equal(..) => a == b,
                    };
                    s.wrapping_add(evaluate(offsets[usize::from(take)], row))
                }))
            }
        }
    }
}

#[inline]
fn evaluate([c, x, y, xx, xy, yy]: Terms, [a, b]: [i64; 2]) -> i64 {
    let (a, b) = (Wrapping(a), Wrapping(b));
    (c + a * (x + a * xx + b * xy) + b * (y + b * yy)).0
}

#[derive(Clone, Copy)]
enum Operand {
    Field(usize),
    Uniform(i64),
}

impl Inputs<'_> {
    // Comparisons precede all steps. An accumulator-dependent predicate
    // still uses the ordinary interpreter.
    fn operand(&self, id: u8) -> Option<Operand> {
        if id == self.acc || Some(id) == self.predicate {
            return None;
        }
        if let Some(i) = self.pair.iter().position(|&slot| id == slot) {
            return Some(Operand::Field(i));
        }
        Some(Operand::Uniform(*self.values.get(id as usize)?))
    }
}

impl Operand {
    #[inline]
    fn get(self, row: [i64; 2]) -> i64 {
        match self {
            Self::Field(i) => row[i],
            Self::Uniform(v) => v,
        }
    }
}
