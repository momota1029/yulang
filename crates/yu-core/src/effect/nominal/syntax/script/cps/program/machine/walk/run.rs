//! Each saved continuation owns one window. Tail descent reuses its
//! window, even when the language still charges that edge against depth.
use super::*;

struct Resume {
    pc: usize,
    result: u16,
    remaining: usize,
}

impl Plan<'_> {
    // RecursiveFrames.stack and dispatch_exact. A miss discards this
    // entire private execution; the caller still owns the original entry.
    pub(super) fn run(mut self, p: &Program, mut remaining: usize) -> Option<(V, Cells)> {
        let mut values = vec![Cell::EMPTY; self.width];
        values[..ARGS].copy_from_slice(&self.initial);
        let mut returns = SmallVec::<[Resume; 16]>::new();
        let mut pc = 0;
        let mut base = 0;
        for _ in 0..(1 << 24) {
            let op = self.code[pc];
            pc += 1;
            let read = |Name(i)| {
                if i < FIXED {
                    values[base + i as usize]
                } else {
                    self.fixed[(i - FIXED) as usize]
                }
            };
            let (dst, value) = match op {
                Step::Case(x, arm, dst, miss) => {
                    let Cell::Data(V::Variant(v, false)) = read(x) else {
                        return None;
                    };
                    let test = &p.cases[arm as usize];
                    if v.0.name != test.name {
                        pc = miss;
                        continue;
                    }
                    let Some(dst) = dst else { continue };
                    (dst, Cell::input(v.1.as_ref()?)?)
                }
                Step::Unless(test, miss) => {
                    let Word::Bit(bit) = read(test).number()? else {
                        return None;
                    };
                    if !bit {
                        pc = miss;
                    }
                    continue;
                }
                Step::Unpack(x, start, n) => {
                    let Cell::Data(V::Tuple(fields, false)) = read(x) else {
                        return None;
                    };
                    if fields.len() != n as usize {
                        return None;
                    }
                    for (i, field) in fields.iter().enumerate() {
                        values[base + start as usize + i] = Cell::input(field)?;
                    }
                    continue;
                }
                Step::Item(x, index, dst) => {
                    let Cell::Data(V::Tuple(fields, false)) = read(x) else {
                        return None;
                    };
                    (dst, Cell::input(fields.get(index)?)?)
                }
                Step::Length(x, dst) => {
                    let Cell::Data(x) = read(x) else { return None };
                    let n = primitive::length(x.text().ok()?);
                    (dst, Cell::Scalar(Word::Int(n.try_into().ok()?)))
                }
                Step::Binary(a, op, b, dst) => {
                    let x = read(a).number()?;
                    let y = read(b).number()?;
                    (dst, Cell::Scalar(x.binary(op, y)?))
                }
                Step::Divide(a, div, b, dst) => {
                    let (Word::Int(x), Word::Int(y)) = (read(a).number()?, read(b).number()?)
                    else {
                        return None;
                    };
                    (dst, Cell::Scalar(Word::Int(div.checked(x, y)?)))
                }
                Step::Load(i, dst) => (dst, Cell::Scalar(self.cells[i].1)),
                Step::Store(i, x) => {
                    let next = read(x).number()?;
                    let old = &mut self.cells[i].1;
                    // A representation change needs Machine::store's widening.
                    if !matches!(
                        (*old, next),
                        (Word::Int(_), Word::Int(_))
                            | (Word::Float(_), Word::Float(_))
                            | (Word::Bit(_), Word::Bit(_))
                    ) {
                        return None;
                    }
                    *old = next;
                    continue;
                }
                Step::Not(x, dst) => {
                    let Word::Bit(b) = read(x).number()? else {
                        return None;
                    };
                    (dst, Cell::Scalar(Word::Bit(!b)))
                }
                Step::Descend { args, cost, result } => {
                    let child = remaining.checked_sub(cost)?;
                    // Parallel assignment, including exchanges of two arguments.
                    let args = args.map(read);
                    if let Some(result) = result {
                        returns.push(Resume {
                            pc,
                            result,
                            remaining,
                        });
                        base += self.width;
                        if base + self.width > values.len() {
                            if base + self.width > 1 << 18 {
                                return None;
                            }
                            values.resize(base + self.width, Cell::EMPTY);
                        }
                    }
                    values[base..base + ARGS].copy_from_slice(&args);
                    pc = 0;
                    remaining = child;
                    continue;
                }
                Step::Return(x) => {
                    let result = read(x);
                    let Some(resume) = returns.pop() else {
                        return Some((result.number()?.expand(), self.cells));
                    };
                    pc = resume.pc;
                    remaining = resume.remaining;
                    base -= self.width;
                    (resume.result, result)
                }
                Step::Reject => return None,
            };
            values[base + dst as usize] = value;
        }
        None
    }
}
