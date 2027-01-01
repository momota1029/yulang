//! A direct reply consumes its handler. Leave must deliver the result
//! to the continuation of the operation arm, not the normal arm.
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn shallow_reply(
        &mut self,
        i: usize,
        skip: usize,
        arm: &Arm,
        plan: &linear::Reply,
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
        let Some(answer) = self.shallow_argument(at.base, arm.pc, plan, payload) else {
            return Ok(false);
        };
        let reply = answer.widen(self.p.ports[arm.operation].reply.as_ref())?;
        if TRACE {
            self.report.resumes += 1;
            self.report.shallow_resumes += 1;
        }

        // A request that is itself the result requires no Join at all.
        if self.marks.len() == i + 1
            && self.calls.len() == at.calls
            && self.base == at.base
            && let Some(&Instr::Leave(Src::Local(x))) = self.p.code.get(self.pc)
            && self.base + x as usize == self.regs.len()
        {
            self.pop().ok_or(Invalid)?;
            self.restore(at, width);
            if plan.pending {
                self.regs.extend([payload.clone(), V::Unit]);
            }
            self.regs.push(reply);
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

    // The shot itself is never an input. A failed specialization falls
    // back before publishing a reply or touching any caller slot.
    fn shallow_argument(
        &self,
        base: usize,
        pc: usize,
        plan: &linear::Reply,
        payload: &V,
    ) -> Option<V> {
        let w = plan.width;
        let read = |x, temps: &[V]| match x {
            Src::Local(i) | Src::Take(i) | Src::Shot(i) if i == w => Some(payload.clone()),
            Src::Local(i) | Src::Take(i) | Src::Shot(i) if i > w => {
                temps.get((i - w).checked_sub(2)? as usize).cloned()
            }
            _ => self.read_at(base, x).ok(),
        };
        if pc == plan.call {
            return read(plan.input, &[]);
        }
        let mut temps = SmallVec::<[V; 4]>::new();
        for op in &self.p.code[pc..plan.call] {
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
            temps.truncate((d - w - 2) as usize);
            temps.push(value);
        }
        read(plan.input, &temps)
    }
}

#[cfg(test)]
mod tests;
