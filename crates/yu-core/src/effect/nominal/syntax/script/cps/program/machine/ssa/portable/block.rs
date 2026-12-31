//! A short continuation can keep its parameters in the
//! register file across iterations. The entry loads only the row, the
//! back edge moves results in parallel, and only the exit writes state.
//! A failed arithmetic check still abandons the entire traversal.
use super::*;
pub(super) mod append;
mod choice;
mod sum;
use choice::Choice;

pub(super) struct Block {
    pair: [u8; 2],
    body: Body,
    sink: Sink,
}

const MAX_STEPS: usize = 4;
type Steps = SmallVec<[Step; MAX_STEPS]>;

enum Body {
    Linear(Steps),
    Conditional(Choice),
}

enum Sink {
    One(u8),
    Two([u8; 2], [u8; 2]),
    Map(SmallVec<[u8; 16]>),
}

#[derive(Clone, Copy)]
struct Step {
    dst: u8,
    op: Binary,
    x: u8,
    y: u8,
}

#[derive(Clone, Copy)]
enum Binary {
    Add,
    Sub,
    Mul,
    Divide(real::IntegerDivision),
}

// Every address must fit in a byte before running the loop. The whole
// register file, including uniforms, belongs to this invocation.
type Bank = [i64; 256];

impl Block {
    // Pair setup is optional and larger than the common entry path.
    #[inline(never)]
    pub(super) fn bind(plan: &Plan, prepared: &Prepared, [lo, hi, x, y]: [Id; 4]) -> Option<Self> {
        let code = prepared.code.get(4..)?;
        if plan.nodes.len() > 256 {
            return None;
        }
        // The index and the two address calculations were consumed at
        // entry. If still live, let the full interpreter supply them.
        let slot = |id: Id| {
            if id == prepared.index || id == lo || id == hi {
                return None;
            }
            u8::try_from(id).ok()
        };
        let mut body = if matches!(code.get(1), Some((_, Code::If(..)))) {
            Body::Conditional(Choice::bind(&prepared.code, &slot)?)
        } else {
            Body::Linear(Step::bind(code, &slot)?)
        };
        let sink = match (
            prepared.carried.as_slice(),
            plan.outputs.as_slice(),
            plan.mapped.as_slice(),
        ) {
            (&[(a, 0)], &[b], []) => {
                // The last instruction reads its arguments before the
                // write, so its answer can overwrite the old parameter.
                let dst = slot(a)?;
                if a != b {
                    let last = match &mut body {
                        Body::Linear(steps) => &mut steps.last_mut()?.dst,
                        Body::Conditional(choice) => choice.last_output()?,
                    };
                    if *last != slot(b)? {
                        return None;
                    }
                    *last = dst;
                }
                Sink::One(dst)
            }
            (&[(a, 0), (b, 1)], &[c, d], []) => {
                Sink::Two([slot(a)?, slot(b)?], [slot(c)?, slot(d)?])
            }
            ([], [], ids) if (1..=16).contains(&ids.len()) => {
                Sink::Map(ids.iter().copied().map(slot).collect::<Option<_>>()?)
            }
            _ => return None,
        };
        Some(Self {
            pair: [slot(x)?, slot(y)?],
            body,
            sink,
        })
    }

    pub(super) fn run(
        &self,
        rows: &[[i64; 2]],
        values: &[i64],
        state: &mut [i64],
        mapped: &mut [i64],
    ) -> Option<Outcome> {
        self.consume(rows.iter().copied(), values, state, mapped)
    }

    pub(super) fn consume(
        &self,
        rows: impl ExactSizeIterator<Item = [i64; 2]>,
        values: &[i64],
        state: &mut [i64],
        mapped: &mut [i64],
    ) -> Option<Outcome> {
        let mut bank = [0; 256];
        bank[..values.len()].copy_from_slice(values);
        let [x, y] = self.pair.map(usize::from);
        match &self.body {
            Body::Linear(steps) => self.sink.run(rows, state, mapped, &mut bank, |bank, pair| {
                [bank[x], bank[y]] = pair;
                Step::run(steps, bank)
            }),
            Body::Conditional(choice) => {
                self.sink.run(rows, state, mapped, &mut bank, |bank, pair| {
                    [bank[x], bank[y]] = pair;
                    choice.run(bank)
                })
            }
        }
    }
}

impl Sink {
    #[inline]
    fn run(
        &self,
        rows: impl ExactSizeIterator<Item = [i64; 2]>,
        state: &mut [i64],
        mapped: &mut [i64],
        bank: &mut Bank,
        row: impl Fn(&mut Bank, [i64; 2]) -> Option<()>,
    ) -> Option<Outcome> {
        match self {
            &Sink::One(dst) => {
                let [acc] = state else { return None };
                bank[dst as usize] = *acc;
                for pair in rows {
                    row(bank, pair)?;
                }
                *acc = bank[dst as usize];
            }
            &Sink::Two(dst, src) => {
                let [l, r] = state else { return None };
                let [a, b] = dst.map(usize::from);
                let [c, d] = src.map(usize::from);
                [bank[a], bank[b]] = [*l, *r];
                for pair in rows {
                    row(bank, pair)?;
                    [bank[a], bank[b]] = [bank[c], bank[d]];
                }
                [*l, *r] = [bank[a], bank[b]];
            }
            Sink::Map(ids) => {
                for (pair, out) in rows.zip(mapped.chunks_exact_mut(ids.len())) {
                    row(bank, pair)?;
                    for (dst, &id) in out.iter_mut().zip(ids) {
                        *dst = bank[id as usize];
                    }
                }
            }
        }
        Some(Outcome::Done)
    }
}

impl Step {
    fn bind(code: &[(u16, Code)], slot: &impl Fn(Id) -> Option<u8>) -> Option<Steps> {
        if code.len() > MAX_STEPS {
            return None;
        }
        let mut steps = Steps::new();
        for &(dst, op) in code {
            steps.push(Self::decode(dst, op, slot)?);
        }
        Some(steps)
    }

    fn decode(dst: u16, op: Code, slot: &impl Fn(Id) -> Option<u8>) -> Option<Self> {
        let (op, x, y) = match op {
            Code::Add(x, y) => (Binary::Add, x, y),
            Code::Sub(x, y) => (Binary::Sub, x, y),
            Code::Mul(x, y) => (Binary::Mul, x, y),
            Code::Divide(op, x, y) => (Binary::Divide(op), x, y),
            _ => return None,
        };
        Some(Self {
            dst: slot(dst as Id)?,
            op,
            x: slot(x as Id)?,
            y: slot(y as Id)?,
        })
    }

    #[inline]
    fn run(steps: &[Self], bank: &mut Bank) -> Option<()> {
        for &step in steps {
            step.apply(bank)?;
        }
        Some(())
    }

    #[inline]
    fn apply(self, bank: &mut Bank) -> Option<()> {
        let a = bank[self.x as usize];
        let b = bank[self.y as usize];
        bank[self.dst as usize] = match self.op {
            Binary::Add => a.checked_add(b)?,
            Binary::Sub => a.checked_sub(b)?,
            Binary::Mul => a.checked_mul(b)?,
            Binary::Divide(op) => op.checked(a, b)?,
        };
        Some(())
    }
}

#[cfg(test)]
mod tests;
