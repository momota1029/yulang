//! A for body ends by sending one integer. Its single-use shallow
//! handler replies with unit and carries an integer to the next item.
//! Build the combined recurrence only when the same installation is
//! visible throughout. No state escapes a failed lane evaluation.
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
impl<const TRACE: bool> Machine<'_, TRACE> {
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
            || !matches!(
                self.p.ports[key].argument,
                None | Some(Shape::Number(Base::Int))
            )
            || !self.unrestricted(key)
        {
            return None;
        }
        let i = self.nearest(key)?;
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
        let arm = self.p.handlers[table]
            .arms
            .iter()
            .find(|a| a.operation == key && a.keep)?;
        let t = &self.p.transfers[self.transfer_id(arm, at, 3, 0)? as usize];
        if t.retained || t.reply != UNIT {
            return None;
        }
        let grant = match &self.p.permissions[t.grant] {
            Permission::Glob if i + 1 == self.marks.len() => None,
            g @ Permission::Only(_) if g.allows(self.p.parents[key]) => Some(t.grant),
            _ => return None,
        };
        let V::Small(seed) = self.regs[at.base + 2] else {
            return None;
        };
        let mut formula = Formula { ops: Vec::new() };
        let input = formula.producer(self.p, self.p.code.get(self.pc + 2..last)?, item, payload)?;
        let plan = formula.combine(t, input)?;
        let block = self.lanes.get_or_insert_with(Default::default).traverse(
            &plan,
            &[Word::Unit; real::SLOTS],
            source,
            0,
            len,
            Some(Word::Int(seed)),
            None,
        )?;
        let V::Small(total) = block.result else {
            return None;
        };

        // One local delimiter and one transfer per complete iteration.
        // The final transfer installs the last visible handler.
        let serial = self.serial.checked_add(len.checked_mul(2)?)?;
        if let Some(grant) = grant {
            self.extend_guards(i, grant, len)?;
        }
        let Mark::Handler { installation, .. } = &mut self.marks[i] else {
            unreachable!()
        };
        *installation = serial;
        self.serial = serial;
        self.regs[at.base + 1] = V::Unit;
        self.regs[at.base + 2] = V::Small(total);
        self.pc = exit;
        #[cfg(test)]
        {
            self.report.grouped_steps += len;
        }
        Some(())
    }
}
