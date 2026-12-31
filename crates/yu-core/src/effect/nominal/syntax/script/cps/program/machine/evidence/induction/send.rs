//! Fuse immediate transfers into a private loop recurrence. The column
//! evaluator requires an integer carry, one send and a unit reply per row.
//! SSA can omit the carry and use the reply in the body.
//! No handler or state mutation escapes a failed evaluation.
use super::*;
use batch::Source;
use direct::Word;
use real::Op;
use smallvec::SmallVec;

struct Formula {
    ops: Vec<Op>,
}
impl Formula {
    fn emit(&mut self, make: impl FnOnce(u8) -> Op) -> Option<u8> {
        let i = self.ops.len() + 2;
        if i >= real::SLOTS {
            return None;
        }
        self.ops.push(make(i as u8));
        Some(i as u8)
    }

    fn number(&mut self, s: Src) -> Option<u8> {
        let Src::Small(k) = s else {
            return None;
        };
        self.emit(|i| Op::Integer(i, k.into()))
    }
    fn binary(&mut self, op: Arithmetic, x: u8, y: u8) -> Option<u8> {
        if !matches!(op, Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul) {
            return None;
        }
        self.emit(|i| Op::Binary(i, op, x, y))
    }
    fn producer(&mut self, p: &Program, body: &[Instr], item: u32, payload: Src) -> Option<u8> {
        // Source slot zero is the handler state and slot one is the
        // current item. Temporaries can only read this loop iteration.
        let mut locals = SmallVec::<[u8; 8]>::new();
        locals.push(1);
        let read = |b: &mut Self, locals: &[u8], s| match s {
            Src::Local(k) | Src::Take(k) => locals.get(k.checked_sub(item)? as usize).copied(),
            _ => b.number(s),
        };
        for &instr in body {
            let (dst, result) = match instr {
                Instr::Binary(dst, op, a, b) => {
                    let x = read(self, &locals, a)?;
                    let y = read(self, &locals, b)?;
                    (dst, self.binary(op, x, y)?)
                }
                Instr::Primitive(dst, Builtin::Native(op), args, _) => {
                    let op = real::IntegerDivision::primitive(op)?;
                    let &[a, b] = args.slice(p) else {
                        return None;
                    };
                    let x = read(self, &locals, a)?;
                    let y = read(self, &locals, b)?;
                    (dst, self.emit(|i| Op::DivideInt(i, op, x, y))?)
                }
                _ => return None,
            };
            let index = dst.checked_sub(item)? as usize;
            if index == 0 || index > locals.len() {
                return None;
            }
            locals.truncate(index);
            locals.push(result);
        }
        read(self, &locals, payload)
    }

    fn combine(mut self, t: &Transfer, payload: u8) -> Option<real::Guarded> {
        let [UNIT, output] = *t.args.as_slice() else {
            return None;
        };
        let mut temps = SmallVec::<[u8; 8]>::new();
        let read = |b: &mut Self, temps: &[u8], x| match x {
            OLD => Some(0),
            Input::Payload => Some(payload),
            Input::Temporary(i) => temps.get(i).copied(),
            Input::Owner(s) => b.number(s),
            _ => None,
        };
        for term in &t.operations {
            let next = match *term {
                Eval::Binary(op, x, y) => {
                    let a = read(&mut self, &temps, x)?;
                    let b = read(&mut self, &temps, y)?;
                    self.binary(op, a, b)?
                }
                Eval::Integer(op, x, y) => {
                    let a = read(&mut self, &temps, x)?;
                    let b = read(&mut self, &temps, y)?;
                    self.emit(|i| Op::DivideInt(i, op, a, b))?
                }
                _ => return None,
            };
            temps.push(next);
        }
        let result = read(&mut self, &temps, output)?;
        Some(real::Guarded {
            inputs: Box::new([]),
            code: real::Plan {
                ops: self.ops.into_boxed_slice(),
                outputs: Box::new([result]),
                tuple: false,
            },
        })
    }
}

// Snapshot of the checked installation. No handler may run between
// selecting this destination and committing its final state.
struct Destination {
    mark: usize,
    base: usize,
    transfer: Option<usize>,
    table: usize,
    seed: Option<i64>,
    grant: Option<usize>,
    guard_end: usize,
    ssa: bool,
}

impl<'p, const TRACE: bool> Machine<'p, TRACE> {
    pub(in super::super::super) fn sent_column(
        &mut self,
        source: &Source,
        len: usize,
        item: u32,
        position: u32,
        exit: usize,
    ) -> Option<()> {
        if TRACE
            || self.debugging
            || !(64..=lanes::MAX_CELLS).contains(&len)
            || !matches!(source, Source::Range(_) | Source::Words(_))
            || !matches!(
                self.regs.get(self.base + position as usize),
                Some(V::Small(0))
            )
        {
            return None;
        }
        let last = exit.checked_sub(4)?;
        let [
            Instr::Send(_, key, payload),
            Instr::Leave(Src::Unit),
            Instr::Binary(d, Arithmetic::Add, Src::Local(x) | Src::Take(x), Src::Small(1)),
            Instr::Jump(back),
        ] = *self.p.code.get(last..exit)?
        else {
            return None;
        };
        let Instr::Enter(table, width) = self.p.code[self.pc + 1] else {
            return None;
        };
        if x != position
            || d != position
            || back != self.pc
            || item.checked_add(1)? != width
            || last.checked_sub(self.pc + 2)? > 32
            || self.p.handlers[table]
                .arms
                .iter()
                .any(|a| a.operation == key)
        {
            return None;
        }
        let target = self.send_target(key, false)?;
        let t = &self.p.transfers[target.transfer?];
        if t.reply != UNIT {
            return None;
        }
        let mut formula = Formula { ops: Vec::new() };
        let input = formula.producer(self.p, self.p.code.get(self.pc + 2..last)?, item, payload)?;
        let plan = formula.combine(t, input)?;
        let block = self.lanes.get_or_insert_with(Default::default).traverse(
            &plan,
            &[Word::Unit; real::SLOTS],
            source,
            0,
            len,
            Some(Word::Int(target.seed?)),
            None,
        )?;
        let V::Small(total) = block.result else {
            return None;
        };

        self.commit_sends(target, len, len, Some(total))?;
        self.pc = exit;
        #[cfg(test)]
        {
            self.report.grouped_steps += len;
        }
        Some(())
    }

    // An inlined call adds no handler. A denied parameter crossing
    // is harmless only when its own live activation lies strictly
    // before this handler in lookup order. Require every existing
    // crossing to grant the operation in that case, so a release
    // cannot pair across the omitted segment.
    pub(in super::super::super) fn ssa_callable(&self, key: usize, mut v: &V) -> Option<()> {
        while let V::Crossed(pair, _) = v {
            let run = pair.0;
            if !self.p.permissions[run.first.grant].allows(self.p.parents[key]) {
                let i = self.nearest(key)?;
                if !self.unrestricted(key)
                    || !self.marks[i + 1..].iter().any(|m| {
                        matches!(*m, Mark::Activate(start, n)
                            if run.first.covered(run.len, run.stride, start, n))
                    })
                {
                    return None;
                }
            }
            v = &pair.1;
        }
        Some(())
    }

    // Both exits of a branching arm must independently prove an
    // immediate transfer to this same owner. Never install a decision
    // made here into the general VM's unconditional arm table.
    pub(in super::super::super) fn ssa_handler(
        &self,
        key: usize,
    ) -> Option<(linear::Response<'p>, usize, Option<i64>)> {
        let target = self.send_target(key, true)?;
        let response = match target.transfer {
            Some(id) => linear::Response::Direct(&self.p.transfers[id]),
            None => linear::Response::Branch(Box::new(linear::branch(self.p, target.table, key)?)),
        };
        Some((response, target.table, target.seed))
    }

    // A table is immutable within one Program, but its installation,
    // guards, payload permissions and state belong to this invocation.
    pub(in super::super::super) fn ssa_seed(
        &self,
        key: usize,
        table: usize,
    ) -> Option<Option<i64>> {
        let target = self.send_target(key, true)?;
        (target.table == table).then_some(target.seed)
    }

    // Only called after a successful private evaluation of the plan
    // selected above. Revalidate the dynamic guards without rebuilding
    // the immutable branch graph.
    pub(in super::super::super) fn ssa_commit(
        &mut self,
        key: usize,
        requests: usize,
        installs: usize,
        total: Option<i64>,
    ) -> Option<()> {
        let target = self.send_target(key, true)?;
        self.commit_sends(target, requests, installs, total)
    }

    // As in cut followed by Return, discard the producer and its private
    // cells, then return a scalar from the handler to its caller. No new
    // delimiter or guard is installed by the last, non-resuming request.
    pub(in super::super::super) fn ssa_stop(
        &mut self,
        key: usize,
        resumed: usize,
        installs: usize,
        answer: V,
        publish: impl FnOnce(&mut Self),
    ) -> Run<bool> {
        let Some(mut target) = self.send_target(key, true) else {
            return Ok(false);
        };
        let Mark::Handler { at, width, .. } = self.marks[target.mark] else {
            return Err(Invalid);
        };
        if target.transfer.is_some() || self.advance_sends(&mut target, resumed, installs).is_none()
        {
            return Ok(false);
        }
        // Publication has started. Any VM error from here must propagate,
        // never restart the loop with a partially unwound handler.
        publish(self);
        while self.marks.len() > target.mark {
            self.pop().ok_or(Invalid)?;
        }
        self.restore(at, width);
        self.returned(answer)?;
        Ok(true)
    }

    fn send_target(&self, key: usize, ssa: bool) -> Option<Destination> {
        // Observers record the exact installation at each send. Aggregate
        // counts alone cannot recover these numbers on conditional paths.
        if TRACE
            || self.debugging
            || !matches!(
                self.p.ports[key].argument,
                None | Some(Shape::Number(Base::Int))
            )
        {
            return None;
        }
        let i = self.nearest(key)?;
        // A crossing outside this handler may restrict the operation
        // globally. The ordinary lookup must still select this exact
        // installation, and every reentry below must grant the key.
        if !self.unrestricted(key) && (!ssa || self.restricted(key, i) != Some(i)) {
            return None;
        }
        let Mark::Handler {
            at, width, table, ..
        } = self.marks[i]
        else {
            return None;
        };
        if !(width == 3 || ssa && width == 2)
            || at.calls == 0
            || at.base + width as usize != self.base
            || at.calls + 1 != self.calls.len()
            || self.detached(i, at, width) != width as usize
        {
            return None;
        }
        let arm = self.p.handlers[table]
            .arms
            .iter()
            .find(|a| a.operation == key && a.keep)?;
        if !self.can_transfer(arm, at, width as usize, 0) {
            return None;
        }
        let transfer = arm.transfer.map(|id| id as usize);
        let permission = match transfer {
            Some(id) => {
                let t = &self.p.transfers[id];
                if t.retained {
                    return None;
                }
                t.grant
            }
            None if ssa => {
                // The ordinary path would capture before testing the
                // branch, then either tail-enter its owner or finish the arm.
                self.interrupted(self.base).ok()?;
                let owner = self.p.handlers[table].owner?;
                let root = self.calls[at.calls - 1].root;
                let mode = CallMode {
                    tail: true,
                    edge: Edge::Ordinary,
                };
                if self.p.functions[owner].enter(self.p, owner as u32, Some(root), mode)
                    != (0, root)
                {
                    return None;
                }
                linear::branch_grant(self.p, table)?
            }
            None => return None,
        };
        // Local state delimiters neither handle sends nor affect
        // visibility. detached has checked that their addresses are
        // outside the handler prefix. Leave them in place across commit.
        let mut guard_end = self.marks.len();
        if ssa {
            while guard_end > i + 1 && matches!(self.marks[guard_end - 1], Mark::State { .. }) {
                guard_end -= 1;
            }
        }
        let grant = match &self.p.permissions[permission] {
            Permission::Glob
                if i + 1 == guard_end
                    || ssa
                        && self.marks[i + 1..guard_end]
                            .iter()
                            .all(|m| matches!(m, Mark::Activate(..) | Mark::State { .. })) =>
            {
                None
            }
            g @ Permission::Only(_) if g.allows(self.p.parents[key]) => Some(permission),
            _ => return None,
        };
        // A stateless owner's second argument would alias the producer.
        let seed = if width == 3 {
            let V::Small(n) = self.regs[at.base + 2] else {
                return None;
            };
            Some(n)
        } else {
            None
        };
        Some(Destination {
            mark: i,
            base: at.base,
            transfer,
            table,
            seed,
            grant,
            guard_end,
            ssa,
        })
    }

    fn advance_sends(
        &mut self,
        target: &mut Destination,
        requests: usize,
        installs: usize,
    ) -> Option<()> {
        let serial = self.serial.checked_add(installs)?.checked_add(requests)?;
        if requests != 0
            && let Some(grant) = target.grant
        {
            if self
                .extend_guards(target.mark, grant, requests, target.guard_end)
                .is_none()
            {
                // With additional parameter owners the two runs need
                // not be adjacent. Validate before inserting either.
                let i = target.mark;
                let Mark::Handler { at, .. } = self.marks[i] else {
                    return None;
                };
                let Permission::Only(keys) = &self.p.permissions[grant] else {
                    return None;
                };
                if !target.ssa
                    || !keys.windows(2).all(|w| w[0] < w[1])
                    || !self.marks[i + 1..target.guard_end].iter().all(|m| {
                        matches!(m, Mark::Activate(..) | Mark::Cross(..) | Mark::State { .. })
                    })
                {
                    return None;
                }
                self.activation.checked_add(requests)?.checked_add(1)?;
                self.boundaries.checked_add(requests.checked_mul(2)?)?;
                target.mark = self.guard_transfers(i, at, grant, requests);
            }
        }
        self.serial = serial;
        Some(())
    }

    fn commit_sends(
        &mut self,
        mut target: Destination,
        requests: usize,
        installs: usize,
        total: Option<i64>,
    ) -> Option<()> {
        if target.seed.is_some() != total.is_some() {
            return None;
        }
        self.advance_sends(&mut target, requests, installs)?;
        // An untaken arm must preserve the original handler, including
        // its delayed argument and any externally held label.
        if requests == 0 {
            return Some(());
        }
        // Only the final handler survives. Intermediate labels cannot
        // escape from a loop whose transfers are all immediate.
        let Mark::Handler {
            installation, at, ..
        } = &mut self.marks[target.mark]
        else {
            unreachable!()
        };
        // A branching arm ordinarily makes a fresh tail call. A closure
        // built by its owner later must inherit the last lexical guard,
        // even though older guards remain on the dynamic return path.
        if target.transfer.is_none() && target.grant.is_some() {
            self.calls[at.calls - 1].local = (self.activation, 1);
        }
        *installation = self.serial;
        self.regs[target.base + 1] = V::Unit;
        if let Some(total) = total {
            self.regs[target.base + 2] = V::Small(total);
        }
        Some(())
    }
}
