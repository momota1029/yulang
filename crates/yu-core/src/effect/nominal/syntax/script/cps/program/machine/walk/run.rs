//! Each saved continuation owns one window. Tail descent reuses its
//! window, even when the language still charges that edge against depth.
use super::*;

struct Resume {
    pc: usize,
    result: u16,
    remaining: usize,
}

pub(super) const MAX_STEPS: usize = 1 << 24;
pub(super) const MAX_VALUES: usize = 1 << 18;

impl Template {
    // RecursiveFrames.stack and dispatch_exact. A miss discards this
    // entire private execution; the caller still owns the original entry.
    pub(super) fn run(
        &self,
        p: &Program,
        mut remaining: usize,
        mut inputs: Inputs<'_>,
    ) -> Option<Completed> {
        let mut requests = 0;
        let mut state = inputs.state;
        let mut values = vec![Cell::EMPTY; self.width];
        values[..ARGS].copy_from_slice(&inputs.initial);
        let mut returns = SmallVec::<[Resume; 16]>::new();
        let mut pc = 0;
        let mut base = 0;
        for _steps in 1..=MAX_STEPS {
            let op = self.code[pc];
            pc += 1;
            let read = |Name(i)| {
                if i < FIXED {
                    values[base + i as usize]
                } else {
                    inputs.fixed[(i - FIXED) as usize]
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
                Step::ToFloat(x, dst) => (dst, Cell::Scalar(read(x).number()?.cast(Base::Float)?)),
                Step::RequireFloat(x) => {
                    if !matches!(read(x).number()?, Word::Float(_)) {
                        return None;
                    }
                    continue;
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
                Step::Load(i, dst) => (dst, Cell::Scalar(inputs.cells[inputs.aliases[i]].1)),
                Step::Store(i, x) => {
                    let next = read(x).number()?;
                    let old = &mut inputs.cells[inputs.aliases[i]].1;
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
                Step::Request(payload, dst) => {
                    let Word::Int(_) = read(payload).number()? else {
                        return None;
                    };
                    (dst, Cell::Scalar(Word::Int(state)))
                }
                Step::Resume { reply, next, dst } => {
                    let value = read(reply).number()?;
                    let Word::Int(n) = read(next).number()? else {
                        return None;
                    };
                    state = n;
                    requests += 1;
                    (dst, Cell::Scalar(value))
                }
                Step::Stop(answer) => {
                    let exit = Exit::Stop(read(answer).number()?.expand());
                    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                    self.record_portable(_steps, values.len());
                    return Some(Completed {
                        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                        steps: _steps,
                        exit,
                        cells: inputs.cells,
                        requests,
                        state,
                    });
                }
                Step::Abort(payload) => {
                    let Word::Int(x) = read(payload).number()? else {
                        return None;
                    };
                    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                    self.record_portable(_steps, values.len());
                    return Some(Completed {
                        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                        steps: _steps,
                        exit: Exit::Abort(V::Small(x)),
                        cells: inputs.cells,
                        requests,
                        state,
                    });
                }
                Step::Jump(to) => {
                    pc = to;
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
                            if base + self.width > MAX_VALUES {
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
                        let exit = Exit::Return(result.number()?.expand());
                        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                        self.record_portable(_steps, values.len());
                        return Some(Completed {
                            #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                            steps: _steps,
                            exit,
                            cells: inputs.cells,
                            requests,
                            state,
                        });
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
