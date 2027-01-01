//! Sum independent local resumptions over a range. Every item installs
//! its own handler. No continuation, guard or installation number escapes.
use super::*;
use direct::Word;
use linear::routes::{Routes, Step};

fn closed(f: &Function) -> bool {
    matches!(f.entry, Entry::Code)
        && f.lexical == 0
        && f.records | f.erased | f.delayed == 0
        && f.lists.is_empty()
}

// A thunk may combine captures and local results, but never multiply
// two varying terms. Operand values are checked by shallow::input.
fn affine(instr: &Instr) -> bool {
    let integer = |x| matches!(x, Src::Small(_) | Src::Local(_) | Src::Take(_) | Src::Up(_));
    match *instr {
        Instr::Copy(_, x) => integer(x),
        Instr::Binary(_, Arithmetic::Add | Arithmetic::Sub, x, y) => integer(x) && integer(y),
        Instr::Binary(_, Arithmetic::Mul, Src::Small(_), x)
        | Instr::Binary(_, Arithmetic::Mul, x, Src::Small(_)) => integer(x),
        _ => false,
    }
}

impl Routes {
    // Cycle::read already checked the guards, countdown and affine body
    // on each edge. Locate the actual exit, including a partial last
    // turn. Reject any further branch, even if both endpoints agree.
    fn range_exit(&self, p: &Program, pass: &linear::Forward) -> Option<usize> {
        let (index, period) = if let Some(batch) = &self.batch {
            (batch.counter.checked_sub(1)?, 1)
        } else {
            let cycle = self.cycle.as_ref()?;
            for &(id, _, _) in &cycle.edges {
                if !closed(&p.functions[id as usize]) {
                    return None;
                }
            }
            (cycle.counter, cycle.edges.len())
        };
        let Src::Small(n @ 1..=65536) = *pass.args.get(index)? else {
            return None;
        };
        let mut at = 0;
        for left in (0..=n as usize % period).rev() {
            let Step::Eval(pc, branch) = self.steps[at] else {
                return None;
            };
            let Step::Unless(_, yes, no) = self.steps[branch] else {
                return None;
            };
            let (exit, mut body) = match p.code[pc] {
                Instr::Binary(_, Arithmetic::Eq, _, Src::Small(0))
                | Instr::Binary(_, Arithmetic::Less, _, Src::Small(1)) => (yes, no),
                Instr::Binary(_, Arithmetic::Greater, _, Src::Small(0)) => (no, yes),
                _ => return None,
            };
            if left == 0 {
                let Step::Reply {
                    input,
                    dest,
                    after,
                    thunk,
                } = self.steps[exit]
                else {
                    return None;
                };
                if let Some((captures, begin, end)) = thunk {
                    if !captures
                        .slice(p)
                        .iter()
                        .all(|x| matches!(x, Src::Local(_) | Src::Take(_) | Src::Small(_)))
                        || !p.code[begin..end].iter().all(affine)
                    {
                        return None;
                    }
                }
                if !matches!(
                    input,
                    Src::Local(_) | Src::Take(_) | Src::Small(_) | Src::Up(_)
                ) || !matches!(p.code.get(after), Some(Instr::Return(Src::Local(j))) if *j == dest)
                {
                    return None;
                }
                return Some(after);
            }
            while let Step::Eval(_, next) = self.steps[body] {
                body = next;
            }
            let Step::Tail { next, .. } = self.steps[body] else {
                return None;
            };
            at = next;
        }
        None
    }
}

// A resumed Leave returns directly to the arm. The normal handler
// clause is not executed. The input and reply are the only live values.
fn suffix(code: &[Instr], item: i64, mut value: i64) -> Option<i64> {
    for instr in code.iter().take(9) {
        let read = |x| match x {
            Src::Local(1) | Src::Take(1) => Some(item),
            Src::Local(2) | Src::Take(2) => Some(value),
            Src::Small(n) => Some(i64::from(n)),
            _ => None,
        };
        match *instr {
            Instr::Leave(Src::Local(2)) => return Some(value),
            Instr::Binary(2, op, x, y) if affine(instr) => {
                let Word::Int(n) = Word::whole(read(x)?, op, read(y)?)? else {
                    return None;
                };
                value = n;
            }
            _ => return None,
        }
    }
    None
}

pub(in super::super::super) struct Replies {
    lo: i64,
    base: i64,
    slope: i128,
    pub serial: usize,
    pub activation: usize,
}

impl Replies {
    pub fn at(&self, x: i64) -> Option<i64> {
        let d = i128::from(x) - i128::from(self.lo);
        i128::from(self.base)
            .checked_add(d.checked_mul(self.slope)?)?
            .try_into()
            .ok()
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super::super) fn local_replies(
        &self,
        target: u32,
        root: u32,
        budget: usize,
        len: usize,
        bounds: impl FnOnce() -> Option<(i64, i64)>,
    ) -> Option<Replies> {
        let p = self.p;
        let f = &p.functions[target as usize];
        let [
            Instr::Enter(table, 2),
            Instr::Send(2, key, Src::Local(1) | Src::Take(1)),
            rest @ ..,
        ] = p.code.get(f.pc..)?
        else {
            return None;
        };
        if TRACE
            || self.debugging
            || self.crossings != 0
            || root == SCALAR
            || !closed(f)
            || f.arity != 1
        {
            return None;
        }
        let handler = &p.handlers[*table];
        let port = &p.ports[*key];
        let arm = handler.arms.iter().find(|a| a.operation == *key)?;
        let linear::Shallow::Via(pass) = arm.shallow.as_deref()? else {
            return None;
        };
        let Src::Function(id) = pass.target else {
            return None;
        };
        if handler.owner != Some(target as usize)
            || !arm.keep
            || arm.transfer.is_some()
            || !matches!(port.argument, None | Some(Shape::Number(Base::Int)))
            || !matches!(port.reply, None | Some(Shape::Number(Base::Int)))
            || pass.width != 2
            || pass.end != arm.pc
            || !pass.tail
            || pass.curried
            || !closed(&p.functions[id as usize])
        {
            return None;
        }
        let linear::Dispatch::Branch(slots) = linear::Dispatch::get(p, id)? else {
            return None;
        };
        if slots.len() != pass.args.len() {
            return None;
        }
        let routes = slots
            .get(pass.shot)?
            .get_or_init(|| Routes::build(p, id, pass.shot))
            .as_ref()?;
        let exit = routes.range_exit(p, pass)?;
        // The caller already charged the fold callback and the function
        // containing Enter. Only its root is inherited by the first hop.
        let owner = Return {
            pc: 0,
            width: 0,
            root,
            cost: 0,
            boundaries: 0,
            local: (0, 0),
        };
        let endpoint =
            |item| {
                let row =
                    self.follow::<true>(pass, Some(owner), V::Function(id), id, routes, |arg| {
                        match arg {
                            Src::Local(1 | 2) | Src::Take(1 | 2) => Some(V::Small(item)),
                            Src::Small(n) => Some(V::Small(i64::from(n))),
                            _ => None,
                        }
                    })?;
                if row.after != Some(exit) || row.extra > budget {
                    return None;
                }
                let V::Small(reply) = row.answer else {
                    return None;
                };
                Some((suffix(rest, item, reply)?, row.guards.count))
            };
        let (lo, hi) = bounds()?;
        let (base, guards) = endpoint(lo)?;
        let slope = if lo == hi {
            0
        } else {
            let (end, other) = endpoint(hi)?;
            let span = i128::from(hi) - i128::from(lo);
            let rise = i128::from(end) - i128::from(base);
            if guards != other || span < 0 || rise % span != 0 {
                return None;
            }
            rise / span
        };
        let serial = self.serial.checked_add(len)?;
        let activation = self.activation.checked_add(guards.checked_mul(len)?)?;
        activation.checked_add(1)?;
        Some(Replies {
            lo,
            base,
            slope,
            serial,
            activation,
        })
    }
}
