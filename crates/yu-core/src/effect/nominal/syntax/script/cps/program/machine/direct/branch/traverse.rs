//! Fold a single closed integer call or map the call directly. Keep
//! the answer table and any mapped output private until the entire
//! traversal succeeds, including its depth and indexing checks.
use super::*;
use batch::Source;

mod caught;
mod fixed;
mod resumed;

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
    operands: Option<(Args, u32)>,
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
        let operands = match args.slice(p) {
            [Src::Local(i) | Src::Take(i)] if *i == arg => None,
            xs if (2..=4).contains(&xs.len()) => Some((args, arg)),
            _ => return None,
        };
        let reverse = match (a, b) {
            (Src::Local(1) | Src::Take(1), Src::Local(3) | Src::Take(3)) => false,
            (Src::Local(3) | Src::Take(3), Src::Local(1) | Src::Take(1)) => true,
            _ => return None,
        };
        Some(Self {
            operands,
            index,
            callee,
            edge,
            op,
            reverse,
        })
    }

    fn apply<F: FnMut(i64) -> Option<i64>>(
        &self,
        answers: &mut Answers<F>,
        xs: &Source,
        offset: usize,
        len: usize,
        acc: Word,
    ) -> Option<V> {
        let Word::Int(seed) = acc else {
            return None;
        };
        let total = match self.op {
            Arithmetic::Add => answers.fold(xs, offset, len, seed, i64::checked_add)?,
            Arithmetic::Mul => answers.fold(xs, offset, len, seed, i64::checked_mul)?,
            Arithmetic::Sub if self.reverse => {
                answers.fold(xs, offset, len, seed, |s, y| y.checked_sub(s))?
            }
            Arithmetic::Sub => answers.fold(xs, offset, len, seed, i64::checked_sub)?,
            _ => return None,
        };
        Some(V::Small(total))
    }
}

// Bind the column and its endpoints once. A boxed column can still
// contain a non-integer at any position, even after a long valid prefix.
#[inline]
fn visit(
    xs: &Source<'_>,
    offset: usize,
    len: usize,
    mut push: impl FnMut(i64) -> Option<()>,
) -> Option<()> {
    match xs {
        Source::Words(words) => {
            for &x in words.get(offset..offset + len)? {
                push(x)?;
            }
        }
        Source::Flat(values, skip) => {
            let first = skip + offset;
            for v in values.range(first..first + len) {
                let V::Small(x) = *v else {
                    return None;
                };
                push(x)?;
            }
        }
        Source::Range(first) => {
            let lo = first.checked_add(offset as i64)?;
            let hi = lo.checked_add((len - 1) as i64)?;
            for x in lo..=hi {
                push(x)?;
            }
        }
        _ => return None,
    }
    Some(())
}

struct Answers<F> {
    slots: [(i64, i64); 64],
    evaluate: F,
}

impl<F: FnMut(i64) -> Option<i64>> Answers<F> {
    fn new(evaluate: F) -> Self {
        // Empty keys must map to a different index. This lets every
        // key, including zero and i64::MIN, use one exact comparison.
        let mut slots = [(0, 0); 64];
        slots[0].0 = 1;
        Self { slots, evaluate }
    }

    #[inline]
    fn get(&mut self, x: i64) -> Option<i64> {
        let pair = &mut self.slots[x as usize & 63];
        if pair.0 != x {
            *pair = (x, (self.evaluate)(x)?);
        }
        Some(pair.1)
    }

    #[inline]
    fn fold(
        &mut self,
        xs: &Source<'_>,
        offset: usize,
        len: usize,
        mut acc: i64,
        join: impl Fn(i64, i64) -> Option<i64>,
    ) -> Option<i64> {
        visit(xs, offset, len, |x| {
            acc = join(acc, self.get(x)?)?;
            Some(())
        })?;
        Some(acc)
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    fn iteration(
        &self,
        target: u32,
        root: u32,
        args: Args,
        item: u32,
        up: &[V],
    ) -> Option<integer::recur::Iteration> {
        if !(2..=4).contains(&args.count) {
            return None;
        }
        let mut initial = SmallVec::new();
        for &operand in args.slice(self.p) {
            initial.push(match operand {
                Src::Local(i) | Src::Take(i) if i == item => None,
                Src::Small(n) => Some(i64::from(n)),
                Src::Const(i) if let V::Small(n) = self.constants[i as usize] => Some(n),
                Src::Up(i) if let V::Small(n) = *up.get(i as usize)? => Some(n),
                _ => return None,
            });
        }
        integer::recur::Iteration::read(self.p, target, root, initial)
    }

    // A unary function may just bind the fixed arguments. Account for
    // its actual tail edge before checking the child's back edge.
    fn through_wrapper(
        &self,
        target: u32,
        root: u32,
        budget: usize,
    ) -> Option<integer::recur::Iteration> {
        let f = &self.p.functions[target as usize];
        if f.arity != 1 || !strict(f) || f.lexical != 0 || !f.lists.is_empty() {
            return None;
        }
        let Instr::Call {
            function: Src::Function(id),
            args,
            tail: true,
            edge: edge @ (Edge::Ordinary | Edge::Invoke),
            ..
        } = self.p.code[f.pc]
        else {
            return None;
        };
        let child = &self.p.functions[id as usize];
        let (cost, next) = child.enter(self.p, id, Some(root), CallMode { tail: true, edge });
        budget.checked_sub(cost)?;
        self.iteration(id, next, args, 1, &[])
    }

    #[inline(never)]
    pub(in super::super::super) fn recursive_items<const MAP: bool>(
        &mut self,
        id: u32,
        up: &[V],
        sequence: Src,
        acc: Word,
        dst: usize,
        exit: usize,
        fresh_function: bool,
    ) -> Option<()> {
        if TRACE || self.debugging {
            return None;
        }
        let f = &self.p.functions[id as usize];
        if !strict(f) || f.arity != if MAP { 1 } else { 2 } {
            return None;
        }
        if !MAP
            && let Word::Int(seed) = acc
            && let Some((done, _len)) = self
                .fixed_tree(id, up, sequence, seed)
                .or_else(|| self.local_exits(id, sequence, seed))
        {
            #[cfg(test)]
            {
                self.report.grouped_steps += _len;
            }
            self.regs[dst] = done;
            self.pc = exit;
            return Some(());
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
        let local = fresh_function
            && f.lexical == 0
            && f.lists.is_empty()
            && match &fold {
                Some(join) => {
                    join.operands.is_none()
                        && self
                            .p
                            .starts_request(self.p.functions[join.callee as usize].pc)
                }
                None => self.p.starts_request(f.pc),
            };
        let min = if local {
            8
        } else if fold.as_ref().is_some_and(|f| f.operands.is_some()) {
            64
        } else {
            128
        };
        if !(min..=lanes::MAX_CELLS).contains(&len) {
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
        if local {
            let input = resumed::Items {
                xs: &xs,
                offset,
                len,
                fold: fold.as_ref(),
                acc,
            };
            let answer = self.local_replies(target, root, budget, len, || {
                let (lo, hi) = input.bounds()?;
                Some((lo, hi, matches!(xs, Source::Range(_))))
            })?;
            let value = input.apply(answer.cut(), |x| answer.at(x))?;
            // A failed endpoint, element or prefix check publishes nothing.
            self.serial = answer.serial;
            self.activation = answer.activation;
            #[cfg(test)]
            {
                self.report.grouped_steps += len;
            }
            self.regs[dst] = value;
            self.pc = exit;
            return Some(());
        }
        if let Some(join) = &fold {
            let sum = matches!(join.op, Arithmetic::Add | Arithmetic::Sub)
                && !join.reverse
                && join.index.is_none()
                && matches!(xs, Source::Range(_));
            let mut call = if let Some((args, item)) = join.operands {
                Some(self.iteration(target, root, args, item, up)?)
            } else if sum {
                self.through_wrapper(target, root, budget)
            } else {
                None
            };
            if sum
                && let Source::Range(first) = xs
                && let Word::Int(seed) = acc
            {
                let span = series::RangeSum {
                    first,
                    len,
                    seed,
                    subtract: join.op == Arithmetic::Sub,
                };
                if let Some(value) = call.as_ref().and_then(|c| c.range_sum(span)) {
                    #[cfg(test)]
                    {
                        self.report.grouped_steps += len;
                    }
                    self.regs[dst] = V::Small(value);
                    self.pc = exit;
                    return Some(());
                }
            }
            if join.operands.is_some() {
                let call = call.as_mut()?;
                let mut run = |input: &Source| {
                    join.apply(&mut Answers::new(|x| call.at(x)), input, offset, len, acc)
                };
                #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                let result = if let Source::Range(first) = xs
                    && join.index.is_none()
                {
                    self.promote_range::<false>(first, len, || run(&Source::Range(first)))
                } else {
                    run(&xs)
                };
                #[cfg(not(all(feature = "jit", target_pointer_width = "64")))]
                let result = run(&xs);
                if let Some(value) = result {
                    #[cfg(test)]
                    {
                        self.report.grouped_steps += len;
                    }
                    self.regs[dst] = value;
                    self.pc = exit;
                }
                // A failed checked traversal already exhausted its attempt.
                // Leave the original Step live rather than retrying SSA.
                return Some(());
            }
        }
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
        // Callee, arguments other than the current item, and depth
        // budget are constant throughout this one traversal.
        #[cfg(not(all(feature = "jit", target_pointer_width = "64")))]
        let mut answers = Answers::new(|x| branch.at(x));
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        let mut answers = Answers::new(|x| {
            if let Some(ref call) = branch {
                call.at(x)
            } else {
                let (call, engine) = tail.as_mut()?;
                call.at(engine, x)
            }
        });
        let result = if let Some(fold) = fold {
            fold.apply(&mut answers, &xs, offset, len, acc)?
        } else {
            let mut out = Vec::new();
            out.try_reserve_exact(len).ok()?;
            visit(&xs, offset, len, |x| {
                out.push(answers.get(x)?);
                Some(())
            })?;
            V::packed(Base::Int, out, None)
        };
        #[cfg(test)]
        {
            self.report.grouped_steps += len;
        }
        self.regs[dst] = result;
        self.pc = exit;
        Some(())
    }
}

#[cfg(test)]
mod tests;
