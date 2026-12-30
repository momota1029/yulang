//! Turn a single ordinary self edge into simultaneous loop arguments.
//! A different bound, closure or step would invalidate the trip count.
use super::*;
use traverse::Counter;

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn cycle(&mut self, k: &mut Continuation, c: Counter) -> Option<()> {
        let f = &self.p.functions[c.id as usize];
        let end = self
            .p
            .code
            .iter()
            .enumerate()
            .skip(c.begin)
            .take(128)
            .find_map(|(pc, op)| matches!(op, Instr::Call { tail: true, .. }).then_some(pc))?;
        let Instr::Call {
            function,
            args,
            edge: Edge::Ordinary,
            ..
        } = self.p.code[end]
        else {
            return None;
        };
        match function {
            Src::Local(0) => (),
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
            let term = if self.m.number_operand(Src::Local(i)).is_some() {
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
        self.statements(k, c.begin, end)?;
        let mut slot = 0;
        for (j, &src) in args.slice(self.p).iter().enumerate() {
            let pos = j as u32 + 1;
            let old = initial[j + 1];
            let next = self.read(k, src)?;
            if c.bound == Src::Local(pos) && old != next {
                return None;
            }
            if pos == c.parameter && !self.advances(old.id()?, next.id()?, c.delta) {
                return None;
            }
            if let Term::Value(_) = old {
                k.bind(self, slot, next.id()?)?;
                slot += 1;
            } else if next != old {
                return None;
            }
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
