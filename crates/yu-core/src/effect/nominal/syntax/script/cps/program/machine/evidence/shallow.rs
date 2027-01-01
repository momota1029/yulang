//! A direct reply consumes its handler. Leave must deliver the result
//! to the continuation of the operation arm, not the normal arm.
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn shallow_reply(
        &mut self,
        i: usize,
        skip: usize,
        arm: &Arm,
        (pc, plan): (usize, &linear::Reply),
        payload: &V,
    ) -> Run<bool> {
        let Mark::Handler {
            at, width, table, ..
        } = self.marks[i]
        else {
            return Err(Invalid);
        };
        // Only the last handler rank can be removed without shifting
        // younger columns. A tail call may reuse an older delimiter.
        if width != plan.width
            || self.positions.last() != Some(&i)
            || (skip != 0 && plan.tail && self.positions.len() > 1)
        {
            return Ok(false);
        }
        let Some(answer) = self.shallow_argument(at.base, pc, plan, payload) else {
            return Ok(false);
        };
        let reply = answer.widen(self.p.ports[arm.operation].reply.as_ref())?;
        if TRACE {
            self.report.resumes += 1;
            self.report.shallow_resumes += 1;
        }

        // A request that is itself the result requires no Join.
        // The same holds if a pure suffix can be discharged now.
        let immediate = self.marks.len() == i + 1
            && self.calls.len() == at.calls
            && self.base == at.base
            && matches!(self.p.code.get(self.pc), Some(&Instr::Leave(Src::Local(x)))
                if self.base + x as usize == self.regs.len());
        let result = if immediate {
            None
        } else {
            self.finish_suffix(i, at, skip, &reply)
        };
        if immediate || result.is_some() {
            #[cfg(test)]
            {
                self.report.finished_suffixes += usize::from(result.is_some());
            }
            self.pop().ok_or(Invalid)?;
            self.restore(at, width);
            if plan.pending {
                self.regs.extend([payload.clone(), V::Unit]);
            }
            self.regs.push(result.unwrap_or(reply));
            self.pc = plan.after;
            return Ok(true);
        }

        // Preserve the suspended window in place. A detached caller
        // returns straight to Leave and never reads the owner slots.
        // Otherwise the resumed code needs its own copy of the prefix.
        let height = at.base + width as usize;
        let old = self.regs.len();
        if plan.pending {
            self.regs.extend([payload.clone(), V::Unit]);
        }
        if skip == 0 {
            self.regs.extend_from_within(at.base..height);
        }
        let shift = self.regs.len() - old;
        if shift != 0 {
            let to = Origin {
                base: at.base + shift,
                ..at
            };
            self.regs[height..].rotate_right(shift);
            self.base += shift;
            for mark in &mut self.marks[i + 1..] {
                *mark = mark.rebase(at, to);
            }
        }
        self.remove_last_handler(i, table);
        self.marks[i] = Mark::Join {
            at,
            width: if plan.pending { width + 2 } else { width },
            pc: plan.after,
            boundaries: 0,
        };
        self.regs.push(reply);
        Ok(true)
    }

    // Only the response register changes. The source window stays put
    // until we have seen the actual exit, so a miss can resume normally.
    // A detached frame has already been checked to return into Leave.
    pub(super) fn finish_suffix(&self, i: usize, at: Origin, skip: usize, reply: &V) -> Option<V> {
        use direct::Word;
        if self.marks.len() != i + 1 {
            return None;
        }
        let detached = skip != 0;
        if detached {
            if self.calls.len() != at.calls + 1 || self.calls[at.calls].boundaries != 0 {
                return None;
            }
        } else if self.calls.len() != at.calls || self.base != at.base {
            return None;
        }
        let slot = (self.regs.len() - self.base) as u32;
        let code = self.p.code.get(self.pc..)?;
        match reply {
            V::Small(n) => self.scalar_suffix(slot, detached, Word::Int(*n), code),
            V::Scalar(n) if !TRACE && matches!(n.as_ref(), Value::Num(_)) => {
                self.scalar_suffix(slot, detached, reply.clone(), code)
            }
            _ => None,
        }
    }

    fn scalar_suffix<T: super::scalar::Cell>(
        &self,
        slot: u32,
        detached: bool,
        mut value: T,
        code: &[Instr],
    ) -> Option<V> {
        for &op in code.iter().take(9) {
            let read = |x| match x {
                Src::Local(j) | Src::Take(j) if j == slot && value.is_integer_cell() => {
                    Some(value.clone())
                }
                Src::Local(j) | Src::Take(j) if j != slot => {
                    match self.regs.get(self.base + j as usize)? {
                        V::Small(x) => Some(T::lift(direct::Word::Int(*x))),
                        _ => None,
                    }
                }
                Src::Small(x) => Some(T::lift(direct::Word::Int(i64::from(x)))),
                _ => None,
            };
            match op {
                Instr::Binary(d, op, x, y) if d == slot => {
                    value = read(x)?.combine(op, read(y)?)?
                }
                Instr::Leave(Src::Local(j)) if j == slot && !detached => {
                    return Some(value.expand());
                }
                Instr::Return(Src::Local(j)) if j == slot && detached => {
                    return Some(value.expand());
                }
                _ => return None,
            }
        }
        None
    }

    // The shot itself is never an input. A failed specialization falls
    // back before publishing a reply or touching any caller slot.
    fn shallow_argument(
        &self,
        base: usize,
        pc: usize,
        plan: &linear::Reply,
        payload: &V,
    ) -> Option<V> {
        if pc == plan.call {
            return self.arm_value(base, plan.width, payload, plan.input);
        }
        input(
            &self.p.code[pc..plan.call],
            plan.width + 2,
            plan.input,
            |x| self.arm_value(base, plan.width, payload, x),
        )
    }

    pub(super) fn arm_test(
        &self,
        base: usize,
        pc: usize,
        end: usize,
        width: u32,
        test: Src,
        payload: &V,
    ) -> Option<usize> {
        let v = input(&self.p.code[pc..end], width + 2, test, |x| {
            self.arm_value(base, width, payload, x)
        })?;
        Some(usize::from(v.bit().ok()?))
    }

    pub(super) fn arm_inputs<'a>(
        &'a self,
        base: usize,
        pc: usize,
        end: usize,
        w: u32,
        payload: &'a V,
    ) -> Option<impl Fn(Src) -> Option<V> + 'a> {
        inputs(&self.p.code[pc..end], w + 2, move |x| {
            self.arm_value(base, w, payload, x)
        })
    }

    pub(super) fn arm_value(&self, base: usize, w: u32, payload: &V, x: Src) -> Option<V> {
        match x {
            Src::Local(i) | Src::Take(i) | Src::Shot(i) if i == w => Some(payload.clone()),
            Src::Local(i) | Src::Take(i) | Src::Shot(i) if i > w => None,
            _ => self.read_at(base, x).ok(),
        }
    }
}

// Most computed arguments contain just one operation. Do not build
// and clone a temporary window for its only reader.
pub(super) fn input(
    code: &[Instr],
    start: u32,
    src: Src,
    outer: impl Fn(Src) -> Option<V>,
) -> Option<V> {
    if let [Instr::Binary(d, op, x, y)] = code
        && *d == start
        && matches!(src,Src::Local(i)|Src::Take(i) if i==start)
    {
        let a = outer(*x)?;
        let b = outer(*y)?;
        if !a.is_scalar() || !b.is_scalar() {
            return None;
        }
        return value::binary(*op, a, b).ok();
    }
    inputs(code, start, outer)?(src)
}

pub(super) fn inputs<'a>(
    code: &[Instr],
    start: u32,
    outer: impl Fn(Src) -> Option<V> + 'a,
) -> Option<impl Fn(Src) -> Option<V> + 'a> {
    let read = move |x, temps: &[V]| match x {
        Src::Local(i) | Src::Take(i) | Src::Shot(i) if i >= start => {
            temps.get((i - start) as usize).cloned()
        }
        _ => outer(x),
    };
    let mut temps = SmallVec::<[V; 4]>::new();
    for op in code {
        let (d, value) = match *op {
            Instr::Copy(d, x) => (d, read(x, &temps)?),
            Instr::Not(d, x) => (d, V::Bit(!read(x, &temps)?.bit().ok()?)),
            Instr::Binary(d, op, x, y) => {
                let a = read(x, &temps)?;
                let b = read(y, &temps)?;
                if !a.is_scalar() || !b.is_scalar() {
                    return None;
                }
                (d, value::binary(op, a, b).ok()?)
            }
            _ => return None,
        };
        temps.truncate(d.checked_sub(start)? as usize);
        temps.push(value);
    }
    Some(move |x| read(x, &temps))
}

#[cfg(test)]
mod tests;
