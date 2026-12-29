//! Fold a single closed integer call or map the call directly. Keep
//! the answer table and any mapped output private until the entire
//! traversal succeeds, including its depth and indexing checks.
use super::*;
use batch::Source;

#[cfg(all(feature = "jit", target_pointer_width = "64"))]
mod tail;

struct Unary {
    test: Arithmetic,
    bound: i32,
    branch: bool,
    body: native::Body,
    budget: usize,
}

impl Unary {
    fn read(p: &Program, id: u32, root: u32, budget: usize) -> Option<Self> {
        let f = &p.functions[id as usize];
        if f.arity != 1 || f.lexical != 0 || !strict(f) {
            return None;
        }
        let [
            Instr::Binary(
                2,
                test @ (Arithmetic::Less | Arithmetic::Greater | Arithmetic::Eq),
                Src::Local(1),
                Src::Small(bound),
            ),
            Instr::Unless(Src::Local(2), no),
            ..,
        ] = p.code[f.pc..]
        else {
            return None;
        };
        let yes = f.pc + 2;
        let (branch, body) = if let Some(body) = native::Body::read(p, id, no, yes, root) {
            (false, body)
        } else {
            (true, native::Body::read(p, id, yes, no, root)?)
        };
        Some(Self {
            test,
            bound,
            branch,
            body,
            budget,
        })
    }

    fn at(&self, x: i64) -> Option<i64> {
        let Word::Bit(test) = Word::whole(x, self.test, self.bound.into())? else {
            return None;
        };
        if test == self.branch {
            self.body.run(x, self.test, test, self.bound, self.budget)
        } else {
            Some(self.body.leaf.unwrap_or(x))
        }
    }
}

fn strict(f: &Function) -> bool {
    matches!(f.entry, Entry::Code) && f.delayed == 0 && f.erased == 0 && f.records == 0
}

struct Fold {
    index: Option<Src>,
    callee: u32,
    edge: Edge,
    op: Arithmetic,
    reverse: bool,
}

impl Fold {
    fn read(p: &Program, pc: usize) -> Option<Self> {
        let (pc, index, arg) = match p.code[pc] {
            Instr::Index(3, list, Src::Local(2) | Src::Take(2)) => (pc + 1, Some(list), 3),
            _ => (pc, None, 2),
        };
        let [
            Instr::Call {
                dest: 3,
                function: Src::Function(callee),
                args,
                tail: false,
                edge: edge @ (Edge::Ordinary | Edge::Invoke | Edge::Scalar),
            },
            Instr::Binary(3, op @ (Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul), a, b),
            Instr::Return(Src::Local(3) | Src::Take(3)),
            ..,
        ] = p.code[pc..]
        else {
            return None;
        };
        if !matches!(args.slice(p), [Src::Local(i) | Src::Take(i)] if *i == arg) {
            return None;
        }
        let reverse = match (a, b) {
            (Src::Local(1) | Src::Take(1), Src::Local(3) | Src::Take(3)) => false,
            (Src::Local(3) | Src::Take(3), Src::Local(1) | Src::Take(1)) => true,
            _ => return None,
        };
        Some(Self {
            index,
            callee,
            edge,
            op,
            reverse,
        })
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    #[inline(never)]
    pub(in super::super::super) fn recursive_items<const MAP: bool>(
        &mut self,
        id: u32,
        up: &[V],
        sequence: Src,
        mut acc: Word,
    ) -> Option<V> {
        if TRACE || self.debugging {
            return None;
        }
        let f = &self.p.functions[id as usize];
        if !strict(f) || f.arity != if MAP { 1 } else { 2 } {
            return None;
        }
        let fold = if MAP {
            if !up.is_empty() {
                return None;
            }
            None
        } else {
            if !matches!(acc, Word::Int(_)) {
                return None;
            }
            Some(Fold::read(self.p, f.pc)?)
        };
        let seq = self.read(sequence).ok()?;
        let (mut xs, len) = Source::from(&seq)?;
        if !(128..=lanes::MAX_CELLS).contains(&len) {
            return None;
        }
        // A partial application has no frame. The final argument
        // enters the callback once and the child enters below it.
        let parent = self.calls.last().map(|frame| frame.root);
        let (cost, root) = f.enter(self.p, id, parent, CallMode::default());
        let budget = self.depth.checked_sub(self.used)?.checked_sub(cost)?;
        let mut offset = 0;
        let (target, root, budget) = if let Some(ref fold) = fold {
            if let Some(list) = fold.index {
                let Source::Range(start) = xs else {
                    return None;
                };
                offset = usize::try_from(start).ok()?;
                let values = match list {
                    Src::Up(i) => up.get(i as usize)?,
                    Src::Global(i) => self.globals.get(i as usize)?.as_ref()?,
                    _ => return None,
                };
                if !matches!(values, V::List(..)) {
                    return None;
                }
                let (source, available) = Source::from(values)?;
                if offset.checked_add(len)? > available {
                    return None;
                }
                xs = source;
            }
            let child = &self.p.functions[fold.callee as usize];
            let mode = CallMode {
                tail: false,
                edge: fold.edge,
            };
            let (cost, root) = child.enter(self.p, fold.callee, Some(root), mode);
            (fold.callee, root, budget.checked_sub(cost)?)
        } else {
            (id, root, budget)
        };
        let branch = Unary::read(self.p, target, root, budget);
        #[cfg(not(all(feature = "jit", target_pointer_width = "64")))]
        let branch = branch?;
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        let mut tail = if branch.is_none() && len >= 1024 {
            let call = tail::Tail::read(self.p, &self.constants, target, root, budget)?;
            let engine = self.lanes.get_or_insert_with(Default::default);
            call.begin(engine, self.p, &self.constants, len);
            Some((call, engine))
        } else {
            None
        };
        let mut out = Vec::new();
        if MAP {
            out.try_reserve_exact(len).ok()?;
        }
        // Fixed callee, captures and budget for this traversal. A
        // collision replaces one whole key/result pair, never a key alone.
        let mut answers = [None; 64];
        for i in offset..offset + len {
            let Word::Int(x) = xs.word(i)? else {
                return None;
            };
            let slot = &mut answers[x as usize & 63];
            let y = match *slot {
                Some((key, value)) if x == key => value,
                _ => {
                    #[cfg(not(all(feature = "jit", target_pointer_width = "64")))]
                    let value = branch.at(x)?;
                    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                    let value = if let Some(ref call) = branch {
                        call.at(x)?
                    } else {
                        let (call, engine) = tail.as_mut()?;
                        call.at(engine, x)?
                    };
                    *slot = Some((x, value));
                    value
                }
            };
            if let Some(ref fold) = fold {
                let y = Word::Int(y);
                acc = if fold.reverse {
                    y.binary(fold.op, acc)?
                } else {
                    acc.binary(fold.op, y)?
                };
            } else {
                out.push(y);
            }
        }
        #[cfg(test)]
        {
            self.report.grouped_steps += len;
        }
        Some(if MAP {
            V::packed(Base::Int, out, None)
        } else {
            acc.expand()
        })
    }
}

#[cfg(test)]
mod tests;
