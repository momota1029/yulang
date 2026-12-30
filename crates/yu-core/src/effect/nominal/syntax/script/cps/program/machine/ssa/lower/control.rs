//! A lexical loop delimiter is a local continuation. The untouched
//! VM tape stays available until all loop-carried values are known.
use super::*;
#[derive(Clone, Copy, PartialEq, Eq)]
enum Exit {
    At(usize),
    Leave,
}

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn iteration(
        &mut self,
        k: &mut Continuation,
        step: usize,
        enter: usize,
        exit: usize,
        pos: u32,
        d: usize,
    ) -> Option<()> {
        let Instr::Enter(table, width) = self.p.code[enter] else {
            return None;
        };
        let handler = &self.p.handlers[table];
        let next = handler.normal;
        if handler.owner.is_some()
            || next.checked_add(2)? != exit
            || enter >= next
            || width.checked_sub(self.item)? as usize != k.slots.len()
            || !matches!(self.p.code.get(next..exit)?,[
                Instr::Binary(dst, Arithmetic::Add,Src::Local(x)|Src::Take(x), Src::Small(1)),
                Instr::Jump(back)] if *dst==pos && *x==pos && *back==step)
        {
            return None;
        }
        self.handlers.push(table);
        k.installs += 1;
        let end = self.segment(k, enter + 1, next, d + 1)?;
        self.handlers.pop();
        (end == Exit::Leave).then_some(())
    }

    fn segment(
        &mut self,
        k: &mut Continuation,
        mut pc: usize,
        limit: usize,
        d: usize,
    ) -> Option<Exit> {
        use Instr::*;
        if d > 24 {
            return None;
        }
        while pc < limit {
            self.budget = self.budget.checked_sub(1)?;
            let op = *self.p.code.get(pc)?;
            pc += 1;
            let (dst, value) = match op {
                Copy(dst, x) => (dst, self.read(k, x)?),
                Binary(dst, op, x, y) => {
                    let a = self.read(k, x)?.id()?;
                    let b = self.read(k, y)?.id()?;
                    (dst, Term::Value(self.binary(op, a, b)?))
                }
                Not(dst, x) => {
                    let a = self.read(k, x)?.id()?;
                    if self.kind(a) != Kind::Bit {
                        return None;
                    }
                    (dst, Term::Value(self.value(Kind::Bit, Op::Not(a))?))
                }
                Primitive(dst, Builtin::Native(op), args, _) => {
                    let div = real::IntegerDivision::primitive(op)?;
                    let &[x, y] = args.slice(self.p) else {
                        return None;
                    };
                    let a = self.read(k, x)?.id()?;
                    let b = self.read(k, y)?.id()?;
                    (dst, Term::Value(self.divide(div, a, b)?))
                }
                Load(dst, r) => {
                    let slot = self.cell(r)?;
                    (dst, Term::Value(k.current(self, slot)))
                }
                Store(r, x, path) if self.p.updates[path as usize].is_empty() => {
                    let slot = self.cell(r)?;
                    let v = self.read(k, x)?.id()?;
                    k.bind(self, slot, v)?;
                    continue;
                }
                Send(dst, key, x) => {
                    let v = self.read(k, x)?.id()?;
                    (dst, self.resume(k, key, v)?)
                }
                Build(dst, product) => (dst, self.product(k, product)?),
                Unpack(dst, x, width) => {
                    let Term::Tuple(i) = self.read(k, x)? else {
                        return None;
                    };
                    if self.products[i].len() != width as usize {
                        return None;
                    }
                    for (j, &t) in self.products[i].iter().enumerate() {
                        k.write(self.item, dst + j as u32, t)?;
                    }
                    continue;
                }
                Tag(dst, _, arg) => {
                    if let Some(a) = arg {
                        self.read(k, a)?;
                    }
                    (dst, Term::Dead)
                }
                // Batch and Bounds only offer shortcuts for the next
                // Step. Check the original loop, including its back edge.
                Batch(_) | Bounds if pc < limit && matches!(self.p.code[pc], Step(..)) => {
                    pc = self.unroll(k, pc, limit, d)?;
                    continue;
                }
                Step(..) | StepFields(..) => {
                    pc = self.unroll(k, pc - 1, limit, d)?;
                    continue;
                }
                Jump(to) if to >= pc => {
                    pc = to;
                    continue;
                }
                Unless(x, to) if to >= pc && to <= limit => {
                    let test = self.read(k, x)?.id()?;
                    let split = self.split(test)?;
                    let mut other = k.alternative();
                    let yes = self.segment(k, pc, to, d + 1)?;
                    let alternate = self.otherwise(split)?;
                    let stop = match yes {
                        Exit::At(i) if i <= limit => i,
                        Exit::Leave => limit,
                        _ => return None,
                    };
                    let no = self.segment(&mut other, to, stop, d + 1)?;
                    if yes != no {
                        return None;
                    }
                    self.join(alternate)?;
                    if yes == Exit::Leave {
                        k.slots.clear();
                        other.slots.clear();
                    }
                    self.merge(k, other, test)?;
                    match yes {
                        Exit::At(i) => pc = i,
                        Exit::Leave => return Some(Exit::Leave),
                    }
                    continue;
                }
                Leave(Src::Unit) => return Some(Exit::Leave),
                _ => return None,
            };
            k.write(self.item, dst, value)?;
        }
        Some(Exit::At(pc))
    }

    pub(super) fn split(&mut self, test: Id) -> Option<(Id, usize)> {
        if self.kind(test) != Kind::Bit {
            return None;
        }
        let start = self.emit(Kind::Bit, Op::If(test, 0))?;
        Some((start, self.available.len()))
    }

    pub(super) fn otherwise(&mut self, (start, scope): (Id, usize)) -> Option<(Id, usize)> {
        self.available.truncate(scope);
        let alt = self.emit(Kind::Bit, Op::Else(0))?;
        let Op::If(_, target) = &mut self.body.plan.nodes[start].op else {
            return None;
        };
        *target = alt;
        Some((alt, scope))
    }

    pub(super) fn join(&mut self, (alt, scope): (Id, usize)) -> Option<()> {
        self.available.truncate(scope);
        let end = self.emit(Kind::Bit, Op::End)?;
        self.body.plan.nodes[alt].op = Op::Else(end);
        Some(())
    }

    pub(super) fn parameter(&mut self, test: Id, a: Id, b: Id) -> Option<Id> {
        if a == b {
            return Some(a);
        }
        if self.kind(a) != self.kind(b) {
            return None;
        }
        self.emit(self.kind(a), Op::Phi(test, a, b))
    }

    fn merge(&mut self, k: &mut Continuation, other: Continuation, test: Id) -> Option<()> {
        if other.installs != k.installs {
            return None;
        }
        for slot in 0..self.roots.len() {
            let yes = k.current(self, slot);
            let no = other.current(self, slot);
            let arg = self.parameter(test, yes, no)?;
            k.bind(self, slot, arg)?;
        }
        let count = k.slots.len().max(other.slots.len());
        k.slots.resize(count, Term::Dead);
        for (i, x) in k.slots.iter_mut().enumerate() {
            let y = other.slots.get(i).copied().unwrap_or(Term::Dead);
            if *x != y {
                *x = match (*x, y) {
                    (Term::Value(a), Term::Value(b)) if self.kind(a) == self.kind(b) => {
                        Term::Value(self.parameter(test, a, b)?)
                    }
                    _ => Term::Dead,
                };
            }
        }
        Some(())
    }
}

impl Continuation {
    // Both static paths need the same bindings. At run time exactly
    // one of them supplies arguments to the join.
    fn alternative(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            versions: self.versions.clone(),
            installs: self.installs,
        }
    }
}
