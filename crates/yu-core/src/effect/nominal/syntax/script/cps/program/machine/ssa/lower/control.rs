//! A lexical loop delimiter is a local continuation. The untouched
//! VM tape stays available until all loop-carried values are known.
use super::*;
#[derive(Clone, Copy, PartialEq, Eq)]
enum Exit {
    At(usize),
    Leave,
    Returned(Term),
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

    pub(super) fn return_value(
        &mut self,
        k: &mut Continuation,
        pc: usize,
        d: usize,
    ) -> Option<Term> {
        let Exit::Returned(x) = self.segment(k, pc, self.p.code.len(), d)? else {
            return None;
        };
        Some(x)
    }

    pub(super) fn statements(&mut self, k: &mut Continuation, pc: usize, end: usize) -> Option<()> {
        (self.segment(k, pc, end, 0)? == Exit::At(end)).then_some(())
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
                Cast(dst, x, _) | Widen(dst, x, ..) if self.p.requires_float(op) => {
                    let input = self.read(k, x)?.id()?;
                    (dst, Term::Value(self.as_float(input)?))
                }
                Index(dst, xs, i) => {
                    let col = self.read(k, xs)?;
                    let i = self.read(k, i)?.id()?;
                    (dst, self.index(col, i)?)
                }
                Project(dst, x, key) => {
                    let object = self.read(k, x)?;
                    (dst, self.project(object, key)?)
                }
                Argument(dst, f, x, ready) => {
                    let callee = self.read(k, f)?;
                    self.strict(callee)?;
                    let arg = self.read(k, x)?;
                    // A strict parameter forces a suspended argument exactly
                    // here. Thread any requests through the same versions.
                    let actual = if ready {
                        arg
                    } else {
                        self.apply(k, arg, vec![], CallMode::default(), d)?
                    };
                    (dst, actual)
                }
                Closure(dst, id, args) if args.count <= 16 => {
                    let captures = args
                        .slice(self.p)
                        .iter()
                        .map(|&x| self.read(k, x))
                        .collect::<Option<_>>()?;
                    (dst, self.function(id, captures, vec![])?)
                }
                Call {
                    dest,
                    function,
                    args,
                    tail,
                    edge,
                } if args.count <= 16 => {
                    let callee = self.read(k, function)?;
                    let actual = args
                        .slice(self.p)
                        .iter()
                        .map(|&x| self.read(k, x))
                        .collect::<Option<_>>()?;
                    let result = self.apply(k, callee, actual, CallMode { tail, edge }, d)?;
                    (dest, result)
                }
                Return(x) if !self.stack.is_empty() => {
                    let result = self.read(k, x)?;
                    match result {
                        Term::Value(_) => (),
                        Term::Tuple(_) | Term::List(_) | Term::Prefix(..) | Term::Record(..)
                            if self.plain(result, &mut 32) =>
                        {
                            ()
                        }
                        _ => return None,
                    }
                    return Some(Exit::Returned(result));
                }
                Binary(dst, op, x, y) => {
                    let a = self.read(k, x)?;
                    let b = self.read(k, y)?;
                    if matches!(a, Term::Array(..)) && op == Arithmetic::Add && pc < limit {
                        self.append(dst, a, b, self.p.code[pc])?;
                        pc += 1;
                        (dst, Term::Dead)
                    } else {
                        (dst, Term::Value(self.binary(op, a.id()?, b.id()?)?))
                    }
                }
                Not(dst, x) => {
                    let a = self.read(k, x)?.id()?;
                    if self.kind(a) != Kind::Bit {
                        return None;
                    }
                    (dst, Term::Value(self.value(Kind::Bit, Op::Not(a))?))
                }
                Primitive(dst, Builtin::Length, args, _) => {
                    let &[x] = args.slice(self.p) else {
                        return None;
                    };
                    let list = self.read(k, x)?;
                    (dst, Term::Value(self.list_length(list)?))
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
                Load(dst, r) if self.stack.is_empty() => (dst, self.load(k, r)?),
                Store(r, x, path) if self.stack.is_empty() => {
                    self.store(k, r, x, path)?;
                    continue;
                }
                Send(dst, key, x) => {
                    let v = self.read(k, x)?.id()?;
                    (dst, self.resume(k, key, v)?)
                }
                Build(dst, product) => (dst, self.product(k, product)?),
                Range(dst, Src::Small(lo), Src::Small(hi), inclusive) => {
                    let end = i64::from(hi) + i64::from(inclusive);
                    let start = i64::from(lo);
                    if end - start > 16 {
                        return None;
                    }
                    let mut items = Vec::new();
                    for n in start..end {
                        items.push(Term::Value(self.literal(Word::Int(n))?));
                    }
                    let id = self.products.len();
                    self.products.push(items);
                    (dst, Term::Range(id))
                }
                Reduce(fun, acc) => {
                    pc = self.fold(k, fun, acc, pc, limit, d)?;
                    continue;
                }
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
                Batch(_) | Bounds
                    if self.stack.is_empty()
                        && pc < limit
                        && matches!(self.p.code[pc], Step(..)) =>
                {
                    pc = self.unroll(k, pc, limit, d)?;
                    continue;
                }
                Step(..) | StepFields(..) if self.stack.is_empty() => {
                    pc = self.unroll(k, pc - 1, limit, d)?;
                    continue;
                }
                Jump(to) if to >= pc => {
                    pc = to;
                    continue;
                }
                Unless(x, to) if to >= pc && to <= limit => {
                    let test = self.read(k, x)?.id()?;
                    if pc < to && self.kind(test) == Kind::Bit && self.exits_loop(k, pc) {
                        self.emit(Kind::Bit, Op::BreakIf(test, k.installs))?;
                        self.body.can_break = true;
                        pc = to;
                        continue;
                    }
                    let split = self.split(test)?;
                    let mut other = self.alternative(k);
                    let yes = self.segment(k, pc, to, d + 1)?;
                    let alternate = self.otherwise(split)?;
                    let stop = match yes {
                        Exit::At(i) if i <= limit => i,
                        Exit::Leave | Exit::Returned(_) => limit,
                        _ => return None,
                    };
                    let no = self.segment(&mut other, to, stop, d + 1)?;
                    if let (Exit::Returned(a), Exit::Returned(b)) = (yes, no) {
                        self.join(alternate)?;
                        // Join the returned fields and the versions of
                        // state live on the selected edge.
                        self.merge_state(k, &other, test)?;
                        self.recycle(other);
                        return Some(Exit::Returned(self.merge_value(test, a, b)?));
                    }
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
                        Exit::Returned(_) => return None,
                    }
                    continue;
                }
                Leave(Src::Unit) if self.stack.is_empty() => return Some(Exit::Leave),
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

    pub(super) fn merge_state(
        &mut self,
        k: &mut Continuation,
        other: &Continuation,
        test: Id,
    ) -> Option<()> {
        if other.installs != k.installs {
            return None;
        }
        // A join still accounts for every root discovered in either arm.
        k.versions
            .extend_from_slice(&self.roots[k.versions.len()..]);
        for slot in 0..self.roots.len() {
            let yes = k.current(self, slot);
            let no = other.current(self, slot);
            if yes != no {
                let arg = self.parameter(test, yes, no)?;
                k.bind(self, slot, arg)?;
            }
        }
        Some(())
    }

    fn merge(&mut self, k: &mut Continuation, other: Continuation, test: Id) -> Option<()> {
        self.merge_state(k, &other, test)?;
        let count = k.slots.len().max(other.slots.len());
        k.slots.resize(count, Term::Dead);
        for (i, x) in k.slots.iter_mut().enumerate() {
            let y = other.slots.get(i).copied().unwrap_or(Term::Dead);
            if *x != y {
                *x = self.merge_value(test, *x, y).unwrap_or(Term::Dead);
            }
        }
        self.recycle(other);
        Some(())
    }

    // Only compiler scratch is recycled. Both branches keep independent
    // snapshots until their scalar and aggregate joins have finished.
    pub(super) fn alternative(&mut self, k: &Continuation) -> Continuation {
        let mut other = self.spare.pop().unwrap_or_default();
        other.slots.clone_from(&k.slots);
        other.versions.clone_from(&k.versions);
        other.installs = k.installs;
        other
    }

    pub(super) fn recycle(&mut self, mut frame: Continuation) {
        frame.slots.clear();
        frame.versions.clear();
        self.spare.push(frame);
    }
}
