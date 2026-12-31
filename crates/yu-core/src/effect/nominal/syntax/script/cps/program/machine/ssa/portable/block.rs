//! A short straight-line continuation can keep its parameters in the
//! register file across iterations. The entry loads only the row, the
//! back edge moves results in parallel, and only the exit writes state.
//! A failed arithmetic check still abandons the entire traversal.
use super::*;

pub(super) struct Block {
    pair: [u8; 2],
    steps: SmallVec<[Step; 4]>,
    sink: Sink,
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
    pub(super) fn bind(plan: &Plan, prepared: &Prepared, [lo, hi, x, y]: [Id; 4]) -> Option<Self> {
        let code = prepared.code.get(4..)?;
        if code.len() > 4 || plan.nodes.len() > 256 {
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
        let mut steps = SmallVec::<[Step; 4]>::new();
        for &(dst, op) in code {
            let (op, x, y) = match op {
                Code::Add(x, y) => (Binary::Add, x, y),
                Code::Sub(x, y) => (Binary::Sub, x, y),
                Code::Mul(x, y) => (Binary::Mul, x, y),
                Code::Divide(op, x, y) => (Binary::Divide(op), x, y),
                _ => return None,
            };
            steps.push(Step {
                dst: slot(dst as Id)?,
                op,
                x: slot(x as Id)?,
                y: slot(y as Id)?,
            });
        }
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
                    let last = steps.last_mut()?;
                    if last.dst != slot(b)? {
                        return None;
                    }
                    last.dst = dst;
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
            steps,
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
        let mut bank = [0; 256];
        bank[..values.len()].copy_from_slice(values);
        let [x, y] = self.pair.map(usize::from);
        let steps = self.steps.as_slice();
        let row = |bank: &mut Bank, pair: [i64; 2]| {
            [bank[x], bank[y]] = pair;
            for &step in steps {
                step.apply(bank)?;
            }
            Some(())
        };
        match &self.sink {
            &Sink::One(dst) => {
                let [acc] = state else { return None };
                bank[dst as usize] = *acc;
                for &pair in rows {
                    row(&mut bank, pair)?;
                }
                *acc = bank[dst as usize];
            }
            &Sink::Two(dst, src) => {
                let [l, r] = state else { return None };
                let [a, b] = dst.map(usize::from);
                let [c, d] = src.map(usize::from);
                [bank[a], bank[b]] = [*l, *r];
                for &pair in rows {
                    row(&mut bank, pair)?;
                    [bank[a], bank[b]] = [bank[c], bank[d]];
                }
                [*l, *r] = [bank[a], bank[b]];
            }
            Sink::Map(ids) => {
                for (&pair, out) in rows.iter().zip(mapped.chunks_exact_mut(ids.len())) {
                    row(&mut bank, pair)?;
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
