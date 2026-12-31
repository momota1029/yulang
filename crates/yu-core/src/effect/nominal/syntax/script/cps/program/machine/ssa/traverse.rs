//! A fold carries its accumulator, a tail call carries its arguments,
//! and a non-tail call carries the answer of its child.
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
    Map {
        fun: Src,
        column: Option<Src>,
    },
    Recursion(Counter),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Counter {
    pub id: u32,
    pub parameter: u32,
    pub bound: Src,
    pub delta: i64,
    pub begin: usize,
    pub result: Src,
    pub call: usize,
    pub tail: bool,
    pub thunk: Option<usize>,
}

impl<const T: bool> Machine<'_, T> {
    pub(in super::super) fn ssa_products<const MAP: bool>(
        &mut self,
        fun: Src,
        acc: u32,
        sequence: Src,
        exit: usize,
    ) -> Option<Run<()>> {
        let rows = self.read(sequence).ok()?;
        let len = match rows.pair_rows() {
            Some(pairs) => pairs.len(),
            None => {
                let (layout, words) = rows.product_words()?;
                words.len() / layout.width
            }
        };
        let (site, finish) = if MAP {
            (
                Site::Map {
                    fun,
                    column: Some(sequence),
                },
                Finish::Map(acc, exit),
            )
        } else {
            (
                Site::Fold {
                    fun,
                    acc,
                    column: Some(sequence),
                },
                Finish::Fold(acc, exit),
            )
        };
        // Once a product traversal misses, resume at Step. In particular,
        // do not attempt the same failed fold after the scalar probes.
        Some(self.execute_ssa(site, 0, len, 0, finish).unwrap_or(Ok(())))
    }

    pub(in super::super) fn ssa_fold(
        &mut self,
        fun: Src,
        acc: u32,
        sequence: Src,
        position: u32,
        exit: usize,
    ) -> Option<Run<()>> {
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
        self.execute_ssa(
            Site::Fold { fun, acc, column },
            start,
            len,
            0,
            Finish::Fold(acc, exit),
        )
    }

    // The direct integer traversal has already checked this callback.
    // Keep its cheaper decoder until the same site earns native code.
    // The only private results here are a scalar fold or a pair column.
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    pub(in super::super) fn promote_range<const MAP: bool>(
        &mut self,
        first: i64,
        len: usize,
        direct: impl FnOnce() -> Option<V>,
    ) -> Option<V> {
        if MAP
            && len < native::THRESHOLD
            && self.p.ssa.first_range(self.pc)
            && native::Executable::cold()
        {
            // This direct traversal does not contribute to plan heat.
            // On subsequent visits the usual promotion rules apply.
            return direct();
        }
        let Some((body, mut args)) = self.integer_range_plan::<MAP>() else {
            return direct();
        };
        let code =
            if let Some(code) = native::Executable::lookup(&body.plan, args.inputs.len(), &[]) {
                self.report.ssa_native_hits += 1;
                Some(code)
            } else if len >= native::THRESHOLD || body.heat.claim() {
                native::Executable::build(&body.plan, args.inputs.len(), self.report, &[])
            } else {
                None
            };
        let Some(code) = code else {
            let result = direct()?;
            body.heat.record(len);
            return Some(result);
        };
        let mut output = collect::Output::new(&body, len)?;
        if let Some(Outcome::Done) = code.run(first, len, &mut args, output.words()) {
            self.report.ssa_steps += len;
            self.report.ssa_native_steps += len;
            return Some(if MAP {
                output.finish()
            } else {
                V::Small(args.state[0])
            });
        }
        self.report.ssa_rollbacks += 1;
        None
    }

    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    fn integer_range_plan<const MAP: bool>(&mut self) -> Option<(Arc<Template>, Bindings)> {
        let site = match *self.p.code.get(self.pc.checked_sub(1)?)? {
            Instr::Map(fun, _) if MAP => Site::Map { fun, column: None },
            Instr::Reduce(fun, acc) if !MAP => Site::Fold {
                fun,
                acc,
                column: None,
            },
            _ => return None,
        };
        let Instr::Step(_, _, Src::Local(pos), _) = self.p.code[self.pc] else {
            return None;
        };
        if !matches!(self.regs.get(self.base + pos as usize), Some(V::Small(0))) {
            return None;
        }
        let (body, args) = self.ssa_plan(site)?;
        if self.depth.checked_sub(self.used)? < body.depth
            || body.handler.is_some()
            || body.installs != 0
            || !args.columns.is_empty()
        {
            return None;
        }
        if MAP {
            if !body.plan.outputs.is_empty() || body.plan.mapped.len() != 2 {
                return None;
            }
        } else if body.result != Some(0)
            || body.plan.outputs.len() != 1
            || body.plan.nodes[body.plan.outputs[0]].kind != Kind::Int
        {
            return None;
        }
        Some((body, args))
    }

    // Called only after the VM has entered and charged the initial frame.
    // Demand a self edge with a known charge and the same root throughout.
    pub(in super::super) fn ssa_recursion(&mut self, id: u32) -> Option<Run<()>> {
        let fun = &self.p.functions[id as usize];
        let root = self.calls.last()?.root;
        if (root != id && root != SCALAR)
            || !matches!(fun.entry, Entry::Code)
            || fun.erased | fun.delayed != 0
            || !(1..=16).contains(&fun.arity)
        {
            return None;
        }
        let (counter, len) = Counter::recognize(self, id)?;
        let Instr::Call { edge, tail, .. } = self.p.code[counter.call] else {
            return None;
        };
        if counter.tail
            && (root == SCALAR
                || !self.regs[self.base + 1..].iter().any(|v| {
                    matches!(
                        v.numeric_view(),
                        Some(V::Function(_) | V::Closure(..) | V::Partial(_) | V::List(..))
                    )
                }))
        {
            return None;
        }
        let (cost, next) = fun.enter(self.p, id, Some(root), CallMode { tail, edge });
        if next != root {
            return None;
        }
        // On return the frames are visited from the deepest caller
        // to the initial one. Use offsets -(len-1), ..., -1, 0.
        let start = if counter.tail { 0 } else { 1 - len as i64 };
        self.execute_ssa(
            Site::Recursion(counter),
            start,
            len,
            cost.checked_mul(len)?,
            Finish::Return,
        )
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
        let Return(result) = *m.p.code.get(exit)? else {
            return None;
        };
        if let Some((x, src)) = length {
            if x != test || bound != Src::Local(test) {
                return None;
            }
            bound = src;
        }
        if !matches!(bound,Src::Local(i) if i>0 && i<test)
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
        let len = usize::try_from(n).ok()?;
        if !(64..=lanes::MAX_CELLS).contains(&len) {
            return None;
        }
        let call = m.p.code.get(begin..)?.iter().take(128).position(|op| {
            matches!(*op,Call{function,edge:Edge::Ordinary|Edge::Invoke,..}
                if function==Src::Function(id)||function==Src::Local(0))
        })? + begin;
        let Call {
            tail, edge, dest, ..
        } = m.p.code[call]
        else {
            return None;
        };
        // A tail call *inside* a suspended argument still has a return
        // continuation in the parent. Recognize only a direct, charged
        // self invocation in a closed thunk forced immediately below.
        let thunk = (begin..call).find(|&pc| matches!(m.p.code[pc],Jump(to) if to==call+2));
        if thunk.is_some()
            && (!tail
                || edge != Edge::Invoke
                || m.calls.last()?.root == SCALAR
                || !matches!(m.p.code.get(call+1),Some(Return(Src::Local(slot)|Src::Take(slot))) if *slot==dest))
        {
            return None;
        }
        let tail = tail && thunk.is_none();
        let result = match result {
            Src::Take(i) | Src::Local(i) if (1..test).contains(&i) && (tail || i != parameter) => {
                Src::Local(i)
            }
            Src::Const(_) | Src::Small(_) | Src::Up(_) | Src::Global(_) | Src::Bit(_) if !tail => {
                result
            }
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
                call,
                tail,
                thunk,
            },
            len,
        ))
    }
}
