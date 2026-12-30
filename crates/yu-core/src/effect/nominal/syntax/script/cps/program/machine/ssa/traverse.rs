//! A fold passes its accumulator to the next iteration. A counted tail call
//! passes all numeric parameters simultaneously. In both cases the only
//! result visible to the calling VM is the final scalar.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Site {
    Loop {
        item: u32,
        exit: usize,
        column: Option<Src>,
    },
    Fold {
        fun: Src,
        acc: u32,
        column: Option<Src>,
    },
    Tail(Counter),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Counter {
    pub id: u32,
    pub parameter: u32,
    pub bound: Src,
    pub delta: i64,
    pub begin: usize,
    pub result: u32,
}

impl<const T: bool> Machine<'_, T> {
    pub(in super::super) fn ssa_fold(
        &mut self,
        fun: Src,
        acc: u32,
        sequence: Src,
        position: u32,
    ) -> Option<V> {
        if T || self.debugging
            || !matches!(
                self.regs.get(self.base + position as usize),
                Some(V::Small(0))
            )
            || self.calls.last().is_some_and(|r| r.root == SCALAR)
        {
            return None;
        }
        let xs = self.read(sequence).ok()?;
        let (start, len, column) = match &xs {
            V::Range(_) => {
                let (batch::Source::Range(first), len) = batch::Source::from(&xs)? else {
                    return None;
                };
                (first, len, None)
            }
            V::List(..) => (0, xs.len().ok()?, Some(sequence)),
            _ => return None,
        };
        self.ssa_value(Site::Fold { fun, acc, column }, start, len, acc, 0)
    }

    // Called only after the VM has entered and charged the initial frame.
    // Demand a self edge with a known charge and the same root throughout.
    pub(in super::super) fn ssa_tail(&mut self, id: u32) -> Option<V> {
        let fun = &self.p.functions[id as usize];
        if self.calls.last()?.root != id
            || !matches!(fun.entry, Entry::Code)
            || fun.erased | fun.delayed != 0
            || !(2..=16).contains(&fun.arity)
            || !self.regs[self.base + 1..].iter().any(|v| {
                matches!(
                    v.numeric_view(),
                    Some(V::Function(_) | V::Closure(..) | V::Partial(_) | V::List(..))
                )
            })
        {
            return None;
        }
        let (counter, len) = Counter::recognize(self, id)?;
        let (cost, root) = fun.enter(
            self.p,
            id,
            Some(id),
            CallMode {
                tail: true,
                edge: Edge::Ordinary,
            },
        );
        if root != id {
            return None;
        }
        self.ssa_value(
            Site::Tail(counter),
            0,
            len,
            counter.result,
            cost.checked_mul(len)?,
        )
    }

    fn ssa_value(
        &mut self,
        site: Site,
        start: i64,
        len: usize,
        result: u32,
        cost: usize,
    ) -> Option<V> {
        if !(64..=lanes::MAX_CELLS).contains(&len) {
            return None;
        }
        start.checked_add((len - 1) as i64)?;
        let remaining = self.depth.checked_sub(self.used)?.checked_sub(cost)?;
        let (body, mut args) = self.ssa_plan(site)?;
        if remaining < body.depth {
            return None;
        }
        let &(_, slot) = body.cells.iter().find(|&&(i, _)| i == result as usize)?;
        let Some((Outcome::Done, native)) = body.evaluate(start, len, &mut args, self.report)
        else {
            self.report.ssa_rollbacks += 1;
            return None;
        };
        let kind = body.plan.nodes[body.plan.outputs[slot]].kind;
        let answer = kind.unpack(args.state[slot]).expand();
        self.completed(&body, Outcome::Done, len, len, native);
        Some(answer)
    }
}

impl Counter {
    fn recognize<const T: bool>(m: &Machine<'_, T>, id: u32) -> Option<(Self, usize)> {
        use Instr::*;
        let f = &m.p.functions[id as usize];
        let mut pc = f.pc;
        let length = if let Instr::Primitive(dst, Builtin::Length, args, _) = *m.p.code.get(pc)? {
            let &[src] = args.slice(m.p) else { return None };
            pc += 1;
            Some((dst, src))
        } else {
            None
        };
        let Binary(test, op, Src::Local(parameter), mut bound) = *m.p.code.get(pc)? else {
            return None;
        };
        let Unless(Src::Local(t), no) = *m.p.code.get(pc + 1)? else {
            return None;
        };
        let yes = pc + 2;
        if t != test || test as usize != f.arity + 1 || !(1..test).contains(&parameter) || no <= yes
        {
            return None;
        }
        let (begin, exit, positive) = if matches!(m.p.code.get(yes), Some(Return(_))) {
            (no, yes, false)
        } else {
            (yes, no, true)
        };
        let Return(Src::Local(result) | Src::Take(result)) = *m.p.code.get(exit)? else {
            return None;
        };
        if let Some((x, src)) = length {
            if x != test || bound != Src::Local(test) {
                return None;
            }
            bound = src;
        }
        if !(1..test).contains(&result)
            || !matches!(bound,Src::Local(i) if i>0 && i<test)
                && !matches!(
                    bound,
                    Src::Const(_) | Src::Small(_) | Src::Up(_) | Src::Global(_)
                )
        {
            return None;
        }
        let Word::Int(a) = m.number_operand(Src::Local(parameter))? else {
            return None;
        };
        let b = if length.is_some() {
            let xs = m.read(bound).ok()?;
            if !xs.is_list() {
                return None;
            }
            i64::try_from(xs.len().ok()?).ok()?
        } else {
            let Word::Int(n) = m.number_operand(bound)? else {
                return None;
            };
            n
        };
        let diff = i128::from(b) - i128::from(a);
        // The body must later prove exactly this step and an invariant bound.
        let (delta, n) = match (op, positive) {
            (Arithmetic::Less, true) => (1, diff),
            (Arithmetic::Greater, true) => (-1, -diff),
            (Arithmetic::Less, false) => (-1, 1 - diff),
            (Arithmetic::Greater, false) => (1, 1 + diff),
            (Arithmetic::Eq, false) => (diff.signum() as i64, diff.abs()),
            _ => return None,
        };
        Some((
            Self {
                id,
                parameter,
                bound,
                delta,
                begin,
                result,
            },
            usize::try_from(n).ok()?,
        ))
    }
}
