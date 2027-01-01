//! Evaluate only strict, effect-free decisions in a private window. A
//! failed guard leaves the caller in exactly the state needed by cut.
use super::super::scalar::Cell;
use super::*;
use direct::Word;
use linear::routes::{Batch, Cycle, Delta, Routes, SLOTS, Step};

fn scalar(v: &V) -> Option<Word> {
    match v {
        V::Unit => Some(Word::Unit),
        _ => Word::number(v),
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn follow<const ENDPOINT: bool>(
        &self,
        pass: &linear::Forward,
        owner: Option<Return>,
        callee: V,
        id: u32,
        routes: &Routes,
        read: impl Fn(Src) -> Option<V>,
    ) -> Option<Prepared> {
        let mut path = Path::new(pass, owner)?;
        self.hop(
            &mut path,
            id,
            pass.shot,
            CallMode {
                tail: pass.tail,
                edge: Edge::Ordinary,
            },
            1,
        )?;
        let mut regs = [Word::Unit; SLOTS];
        let top = pass.args.len() + 1;
        for (j, &x) in pass.args.iter().enumerate() {
            if j != pass.shot {
                regs[j + 1] = scalar(&read(x)?)?;
            }
        }
        if let Some(batch) = &routes.batch
            && matches!(callee, V::Function(_))
        {
            let n = batch.apply(&mut regs)?;
            if n != 0 {
                self.hop(
                    &mut path,
                    id,
                    pass.shot,
                    CallMode {
                        tail: true,
                        edge: Edge::Ordinary,
                    },
                    n,
                )?;
                #[cfg(test)]
                {
                    path.trace.batched = n;
                }
            }
        } else if let Some(cycle) = &routes.cycle
            && matches!(callee, V::Function(_))
            && let Some((initial, repeats)) = cycle.inputs::<TRACE>(&regs[1..top], pass.shot)
        {
            let initial = &initial[..top - 2];
            // Check the depth and the guard budget on the private path
            // before potentially expensive integer powers. If they fail,
            // no arithmetic or handler state will have been published.
            let preflight = !ENDPOINT && !TRACE && series::Series::can_widen(initial, repeats);
            if preflight {
                self.cycles(&mut path, &cycle.edges, repeats)?;
            }
            match cycle.series.forward(initial, repeats, preflight) {
                Some(series::Batch::Checked(values)) => {
                    if !preflight {
                        self.cycles(&mut path, &cycle.edges, repeats)?;
                    }
                    let mut values = values.into_iter();
                    for (i, slot) in regs[1..top].iter_mut().enumerate() {
                        if i != pass.shot {
                            *slot = Word::Int(values.next()?);
                        }
                    }
                }
                Some(series::Batch::Wide(values)) => {
                    let mut values = values.into_iter();
                    let mut wide = [const { V::Unit }; SLOTS];
                    for (i, slot) in wide[1..top].iter_mut().enumerate() {
                        if i != pass.shot {
                            *slot = V::pack(Value::Num(values.next()?));
                        }
                    }
                    return self.finish_route(path, callee, routes, &mut wide, top);
                }
                None if preflight || ENDPOINT => return None,
                None => {}
            }
        }
        self.finish_route(path, callee, routes, &mut regs, top)
    }

    // A full turn returns to the original function and shot position.
    // Use the same graph for residual calls and exits at either width.
    fn finish_route<T: Cell>(
        &self,
        mut path: Path,
        mut callee: V,
        routes: &Routes,
        regs: &mut [T; SLOTS],
        mut top: usize,
    ) -> Option<Prepared> {
        let mut pc = 0;
        for _ in 0..2048 {
            if self.used.checked_add(path.extra)? > self.depth {
                return None;
            }
            let get = |x| match x {
                Src::Local(j) | Src::Take(j) => regs[..top].get(j as usize).cloned(),
                Src::Up(j) => {
                    let V::Closure(_, c) = &callee else {
                        return None;
                    };
                    scalar(c.captures.get(j as usize)?).map(T::lift)
                }
                Src::Const(i) => scalar(self.constants.get(i as usize)?).map(T::lift),
                Src::Small(n) => Some(T::lift(Word::Int(n.into()))),
                Src::Unit => Some(T::lift(Word::Unit)),
                Src::Bit(b) => Some(T::lift(Word::Bit(b))),
                _ => None,
            };
            match routes.steps[pc] {
                Step::General => return None,
                Step::Stop(x) => return Some(path.finish(None, SmallVec::new(), get(x)?.expand())),
                Step::Eval(at, next) => {
                    let (dst, v) = match self.p.code[at] {
                        Instr::Binary(d, op, x, y) => (d, get(x)?.combine(op, get(y)?)?),
                        Instr::Copy(d, x) => (d, get(x)?),
                        Instr::Not(d, x) => (d, T::lift(Word::Bit(!get(x)?.truth()?))),
                        _ => return None,
                    };
                    if dst as usize > top {
                        return None;
                    }
                    regs[dst as usize] = v;
                    top = dst as usize + 1;
                    pc = next;
                }
                Step::Unless(x, yes, no) => {
                    pc = if get(x)?.truth()? { yes } else { no };
                }
                Step::Tail {
                    id,
                    args,
                    slot,
                    edge,
                    next,
                } => {
                    let mut actuals: [T; 8] = std::array::from_fn(|_| T::lift(Word::Unit));
                    for (j, &x) in args.slice(self.p).iter().enumerate() {
                        if j != slot {
                            actuals[j] = get(x)?;
                        }
                    }
                    self.hop(&mut path, id, slot, CallMode { tail: true, edge }, 1)?;
                    top = 1 + args.count as usize;
                    regs[1..top].clone_from_slice(&actuals[..top - 1]);
                    callee = V::Function(id);
                    pc = next;
                }
                Step::Reply {
                    input,
                    dest,
                    after,
                    thunk,
                } => {
                    let answer = if let Some((args, begin, end)) = thunk {
                        path.trace.thunk = true;
                        let body = &self.p.code[begin..end];
                        if !T::allow_thunk(body) {
                            return None;
                        }
                        shallow::input(body, 1, input, |x| {
                            let src = match x {
                                Src::Up(i) => *args.slice(self.p).get(i as usize)?,
                                Src::Local(_) | Src::Take(_) => return None,
                                _ => x,
                            };
                            Some(get(src)?.expand())
                        })?
                    } else {
                        get(input)?.expand()
                    };
                    if dest as usize > top || answer.mobile() {
                        return None;
                    }
                    let mut window = SmallVec::new();
                    window.push(callee);
                    window.extend(regs[1..dest as usize].iter().cloned().map(T::expand));
                    return Some(path.finish(Some(after), window, answer));
                }
            }
        }
        None
    }
}

impl Batch {
    // Intermediate values lie between the endpoints. Keep a bound on
    // logical crossings too, since an escaping result may inspect them.
    fn apply(&self, regs: &mut [Word]) -> Option<usize> {
        let Word::Int(n @ 0..=65536) = regs[self.counter] else {
            return None;
        };
        if n == 0 {
            return Some(0);
        }
        let count = i128::from(n);
        for &(slot, delta) in &self.deltas {
            let Word::Int(x) = regs[slot] else {
                return None;
            };
            let change = match delta {
                Delta::Constant(c) => count * i128::from(c),
                Delta::Counter(sign) => count * (count + 1) / 2 * i128::from(sign),
            };
            regs[slot] = Word::Int((i128::from(x) + change).try_into().ok()?);
        }
        regs[self.counter] = Word::Int(0);
        Some(n as usize)
    }
}

impl Cycle {
    fn inputs<const TRACE: bool>(&self, args: &[Word], shot: usize) -> Option<([i64; 8], usize)> {
        let Word::Int(n) = args[self.counter] else {
            return None;
        };
        let limit = if TRACE { 65536 } else { 1 << 20 };
        if !(1..=limit).contains(&n) {
            return None;
        }
        let repeats = n as usize / self.edges.len();
        if repeats == 0 {
            return None;
        }
        let mut initial = [0i64; 8];
        for (i, &x) in args.iter().enumerate() {
            if i != shot {
                let Word::Int(v) = x else { return None };
                initial[i - usize::from(i > shot)] = v;
            }
        }
        Some((initial, repeats))
    }
}
