//! Compute the first hit of a checked integer progression. Only
//! immediate responses with a stable handler are eligible.
use super::*;
use linear::{Eval, Input, Transfer};

mod send;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy)]
struct Progression {
    start: i64,
    step: i64,
}

impl Progression {
    // In widened arithmetic even a crossing from MIN to MAX is exact.
    fn at(self, n: usize) -> Option<i64> {
        let value = i128::from(self.start)
            .checked_add(i128::from(self.step).checked_mul(i128::try_from(n).ok()?)?)?;
        i64::try_from(value).ok()
    }

    fn first(self, cmp: Arithmetic, bound: i64) -> Option<usize> {
        let gap = i128::from(bound) - i128::from(self.start);
        let d = i128::from(self.step);
        let n = match cmp {
            Arithmetic::Eq if gap == 0 => 0,
            Arithmetic::Eq if d != 0 && gap % d == 0 => gap / d,
            Arithmetic::Less if gap > 0 => 0,
            Arithmetic::Less if d < 0 => gap / d + 1,
            Arithmetic::Greater if gap < 0 => 0,
            Arithmetic::Greater if d > 0 => gap / d + 1,
            _ => return None,
        };
        let n = usize::try_from(n).ok()?;
        self.at(n)?;
        Some(n)
    }
}

fn delta(op: Arithmetic, k: i32) -> Option<i64> {
    match op {
        Arithmetic::Add => Some(i64::from(k)),
        Arithmetic::Sub => Some(-i64::from(k)),
        _ => None,
    }
}

#[derive(Clone, Copy)]
struct Loop {
    get: usize,
    put: Option<usize>,
    cmp: Arithmetic,
    bound: i64,
    step: i64,
}

impl Loop {
    fn read(p: &Program, id: u32) -> Option<Self> {
        use Instr::*;
        use Src::{Local, Small, Take, Unit};
        let f = &p.functions[id as usize];
        if !f.charged
            || f.arity != 1
            || f.delayed != 0
            || f.lexical != 0
            || f.erased != 0
            || f.records != 0
            || !matches!(f.entry, Entry::Code)
        {
            return None;
        }
        let [
            Send(2, get, Unit),
            Binary(3, cmp, Local(index), Small(bound)),
            Unless(Local(3), other),
            Return(Local(2) | Take(2)),
            ..,
        ] = p.code.get(f.pc..)?
        else {
            return None;
        };
        let [Binary(3, op, Local(src) | Take(src), Small(k)), rest @ ..] = p.code.get(*other..)?
        else {
            return None;
        };
        if index != src {
            return None;
        }
        let (put, next) = match (index, rest) {
            (2, [Send(3, key, Local(3) | Take(3)), tail @ ..]) => (Some(*key), tail),
            (1, tail) => (None, tail),
            _ => return None,
        };
        let [
            Call {
                function: Src::Function(child),
                args,
                tail: true,
                edge: Edge::Ordinary,
                ..
            },
            ..,
        ] = next
        else {
            return None;
        };
        let mode = CallMode {
            tail: true,
            edge: Edge::Ordinary,
        };
        if *child != id
            || f.enter(p, id, Some(id), mode) != (0, id)
            || !matches!(
                (put, args.slice(p)),
                (None, [Local(3) | Take(3)]) | (Some(_), [Unit])
            )
        {
            return None;
        }
        Some(Self {
            get: *get,
            put,
            cmp: *cmp,
            bound: i64::from(*bound),
            step: delta(*op, *k)?,
        })
    }
}

const OLD: Input = Input::Owner(Src::Local(2));
const UNIT: Input = Input::Owner(Src::Unit);

// The handler receives its old state or a constant increment thereof.
// A discarded first slot is always the already forced computation.
fn after_read(t: &Transfer) -> Option<i64> {
    if t.reply != OLD {
        return None;
    }
    match (t.args.as_slice(), t.operations.as_slice()) {
        ([UNIT, OLD], []) => Some(0),
        ([UNIT, Input::Temporary(0)], [Eval::Binary(op, OLD, Input::Owner(Src::Small(k)))]) => {
            delta(*op, *k)
        }
        _ => None,
    }
}

struct End {
    handler: usize,
    slot: usize,
    state: i64,
    result: i64,
    serial: usize,
    guard: Option<usize>,
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    fn single_state(&mut self, id: u32) -> Option<End> {
        let [V::Function(current), arg] = &self.regs[self.base..] else {
            return None;
        };
        if *current != id
            || self.debugging
            || !self
                .calls
                .last()
                .is_some_and(|r| r.root == id && r.local.1 == 0)
        {
            return None;
        }
        let task = Loop::read(self.p, id)?;
        let start = match (task.put, arg) {
            (Some(_), V::Unit) => None,
            (None, V::Small(n)) => Some(*n),
            _ => return None,
        };
        let i = self.find(task.get).ok()?;
        if let Some(put) = task.put
            && self.find(put).ok()? != i
        {
            return None;
        }
        let Mark::Handler {
            at,
            width: 3,
            table,
            ..
        } = self.marks[i]
        else {
            return None;
        };
        if at.base + 3 != self.base
            || at.calls + 1 != self.calls.len()
            || self.detached(i, at, 3) != 3
        {
            return None;
        }
        let transfer = |key| {
            let arm = self.p.handlers[table]
                .arms
                .iter()
                .find(|a| a.operation == key && a.keep)?;
            let t = &self.p.transfers[self.transfer_id(arm, at, 3, 0)? as usize];
            (!t.retained).then_some(t)
        };
        if self.p.ports[task.get].argument.is_some() {
            return None;
        }
        let reader = transfer(task.get)?;
        let read_step = after_read(reader)?;
        let grant = |t: &Transfer| {
            (!matches!(self.p.permissions[t.grant], Permission::Glob)).then_some(t.grant)
        };
        let guard = grant(reader);
        if let Some(key) = guard {
            // The first lookup already succeeded. A new guard must
            // permit every operation of all the remaining iterations.
            let allows =
                |op| self.unrestricted(op) && self.p.permissions[key].allows(self.p.parents[op]);
            if !allows(task.get) || task.put.is_some_and(|put| !allows(put)) {
                return None;
            }
        } else if i + 1 != self.marks.len() {
            return None;
        }
        let slot = at.base + 2;
        let V::Small(old) = self.regs[slot] else {
            return None;
        };
        let counter = Progression {
            start: start.unwrap_or(old),
            step: task.step,
        };
        let n = counter.first(task.cmp, task.bound)?;
        let (state, result, changes) = if let Some(put) = task.put {
            let t = transfer(put)?;
            if grant(t) != guard
                || read_step != 0
                || !matches!(
                    self.p.ports[put].argument,
                    None | Some(Shape::Number(Base::Int))
                )
                || !t.operations.is_empty()
                || t.args != [UNIT, Input::Payload]
                || t.reply != UNIT
            {
                return None;
            }
            let last = counter.at(n)?;
            (last, last, n.checked_mul(2)?.checked_add(1)?)
        } else {
            // There is a read at the stop point too. The return arm
            // can observe the state *after* that last response.
            let state = Progression {
                start: old,
                step: read_step,
            };
            let count = n.checked_add(1)?;
            (state.at(count)?, state.at(n)?, count)
        };
        Some(End {
            handler: i,
            guard,
            slot,
            state,
            result,
            serial: self.serial.checked_add(changes)?,
        })
    }

    // InductionEntry.together. The two existing runs are exactly the
    // ones transfer_value would extend on each immediate response.
    // The caller can exclude a suffix of unrelated state delimiters.
    // Check every counter before changing either side of the handler.
    fn extend_guards(&mut self, i: usize, grant: usize, steps: usize, end: usize) -> Option<()> {
        let Permission::Only(keys) = &self.p.permissions[grant] else {
            return None;
        };
        let [
            Mark::Activate(first, outer),
            Mark::Handler { at, .. },
            Mark::Cross(t, inner, 1),
        ] = self.marks.get_mut(i.checked_sub(1)?..end)?
        else {
            return None;
        };
        if at.calls == 0
            || t.grant != grant
            || !matches!(t.edge, Crossing::Guard(x) if x == *first)
            || *outer != *inner
            || (*first).checked_add(*outer)? != self.activation.checked_add(1)?
            || self.calls[at.calls].boundaries != *inner
            || self.calls[at.calls - 1].boundaries < *outer
            || !keys.windows(2).all(|w| w[0] < w[1])
        {
            return None;
        }
        // Both return counts and each granted crossing count are
        // bounded by the total. Keep the exclusive end representable.
        let last = self.activation.checked_add(steps)?;
        last.checked_add(1)?;
        let total = self.boundaries.checked_add(steps.checked_mul(2)?)?;
        *inner += steps;
        *outer += steps;
        self.calls[at.calls].boundaries += steps;
        self.calls[at.calls - 1].boundaries += steps;
        self.activation = last;
        self.boundaries = total;
        self.crossings += steps;
        for &key in keys {
            self.allowed[key as usize] += steps;
        }
        Some(())
    }

    pub(in super::super) fn state_loop(&mut self, id: u32) -> Run<bool> {
        let Some(end) = self.single_state(id) else {
            return Ok(false);
        };
        if let Some(grant) = end.guard
            && self
                .extend_guards(
                    end.handler,
                    grant,
                    end.serial - self.serial,
                    self.marks.len(),
                )
                .is_none()
        {
            return Ok(false);
        }
        let Mark::Handler { installation, .. } = &mut self.marks[end.handler] else {
            return Err(Invalid);
        };
        #[cfg(test)]
        {
            self.report.in_place += end.serial - self.serial;
            self.report.grouped_steps += end.serial - self.serial;
        }
        *installation = end.serial;
        self.serial = end.serial;
        self.regs[end.slot - 1] = V::Unit;
        self.regs[end.slot] = V::Small(end.state);
        self.returned(V::Small(end.result))?;
        Ok(true)
    }
}
