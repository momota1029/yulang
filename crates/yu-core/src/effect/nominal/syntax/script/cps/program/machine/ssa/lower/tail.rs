//! A single self edge either transfers arguments or leaves a return frame.
//! A different bound, closure or step would invalidate the trip count.
use super::*;
use traverse::Counter;

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn cycle(&mut self, k: &mut Continuation, c: Counter, index: Id) -> Option<()> {
        let f = &self.p.functions[c.id as usize];
        let end = c.call;
        let Instr::Call {
            function,
            args,
            dest,
            ..
        } = self.p.code[end]
        else {
            return None;
        };
        match function {
            Src::Local(0) if c.thunk.is_none() => (),
            Src::Function(id)
                if id == c.id && matches!(self.m.regs[self.m.base],V::Function(i) if i==id) =>
            {
                ()
            }
            _ => return None,
        }
        if args.count as usize != f.arity {
            return None;
        }
        let this = self.input(Src::Local(0))?;
        let closure = self.strict(this)?;
        if self.functions[closure].id != c.id {
            return None;
        }
        self.stack.push(closure);
        let mut initial = vec![this];
        for i in 1..=args.count {
            let term = if !c.tail {
                let x = self.input(Src::Local(i))?;
                if i == c.parameter {
                    let op = if c.delta == 1 {
                        Arithmetic::Sub
                    } else {
                        Arithmetic::Add
                    };
                    Term::Value(self.binary(op, x.id()?, index)?)
                } else {
                    x
                }
            } else if self.m.number_operand(Src::Local(i)).is_some() {
                let slot = self.initial(i)?;
                Term::Value(self.roots[slot])
            } else {
                // Any passed function must be the identical handle on
                // the back edge. Its only use is a checked scalar call.
                self.input(Src::Local(i))?
            };
            initial.push(term);
        }
        k.slots.clone_from(&initial);
        k.slots.push(Term::Dead); // The already consumed test.
        self.statements(k, c.begin, c.thunk.unwrap_or(end))?;
        let mut inner;
        let (frame, dest, resume) = if let Some(skip) = c.thunk {
            let Instr::Closure(slot, id, _) = *self.p.code.get(end + 2)? else {
                return None;
            };
            let Instr::Argument(out, callee, Src::Local(src) | Src::Take(src), false) =
                *self.p.code.get(end + 3)?
            else {
                return None;
            };
            let g = &self.p.functions[id as usize];
            if src != slot
                || out != slot
                || g.pc != skip + 1
                || g.arity != 0
                || g.charged
                || !matches!(g.depth, Depth::Closed)
            {
                return None;
            }
            // Force the thunk only for a known strict parameter. Resolve
            // the self arguments in its lexical environment, then resume
            // the pending application in the original caller.
            self.statements(k, end + 2, end + 3)?;
            let target = self.read(k, callee)?;
            self.strict(target)?;
            let thunk = self.read(k, Src::Local(slot))?;
            self.stack.push(self.strict(thunk)?);
            inner = Continuation {
                slots: vec![thunk],
                versions: vec![],
                installs: 0,
            };
            self.statements(&mut inner, skip + 1, end)?;
            (&inner, out, end + 4)
        } else {
            (&*k, dest, end + 1)
        };
        let actual = args
            .slice(self.p)
            .iter()
            .map(|&src| self.read(frame, src))
            .collect::<Option<Vec<_>>>()?;
        if c.thunk.is_some() {
            self.stack.pop();
        }
        let mut slot = 0;
        for (j, next) in actual.into_iter().enumerate() {
            let pos = j as u32 + 1;
            let old = initial[j + 1];
            if c.bound == Src::Local(pos) && old != next {
                return None;
            }
            if pos == c.parameter && !self.advances(old.id()?, next.id()?, c.delta) {
                return None;
            }
            if !c.tail {
                if pos != c.parameter && old != next {
                    return None;
                }
                continue;
            }
            if let Term::Value(_) = old {
                k.bind(self, slot, next.id()?)?;
                if Src::Local(pos) == c.result {
                    self.body.result = Some(slot);
                }
                slot += 1;
            } else if next != old {
                return None;
            }
        }
        if !c.tail {
            // The child result occupies the very slot a real return
            // would write. The immutable arguments above reconstruct the
            // suspended frame. No crossing or request may be reordered.
            if self.body.handler.is_some() {
                return None;
            }
            let initial = self.m.number_operand(c.result)?;
            let slot = self.root(initial)?;
            let root = self.roots[slot];
            self.body
                .bindings
                .push((Location::new(c.result), Guard::Seed(self.kind(root), slot)));
            k.write(0, dest, Term::Value(root))?;
            let result = self.return_value(k, resume, 0)?.id()?;
            if self.body.handler.is_some() {
                return None;
            }
            k.bind(self, slot, result)?;
            self.body.result = Some(slot);
        }
        self.stack.pop();
        Some(())
    }

    fn advances(&self, old: Id, next: Id, delta: i64) -> bool {
        let nodes = &self.body.plan.nodes;
        let constant = |x: Id, n| matches!(nodes[x].op,Op::Constant(v) if v==n);
        match nodes[next].op {
            Op::Binary(Arithmetic::Add, x, y) => {
                x == old && constant(y, delta) || y == old && constant(x, delta)
            }
            Op::Binary(Arithmetic::Sub, x, y) => x == old && constant(y, -delta),
            _ => false,
        }
    }
}
