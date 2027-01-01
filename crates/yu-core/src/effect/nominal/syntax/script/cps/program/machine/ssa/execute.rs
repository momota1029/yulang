//! The register window is the argument vector of the current block.
//! Publish exactly once, either by passing a value to its continuation
//! or by transferring the window itself (calls, effects, multiple results).
use super::*;
use graph::{Block, Next, Target};

impl<'a, const TRACE: bool> Machine<'a, TRACE> {
    pub(in super::super) fn execute_graph(
        &mut self,
        mut visit: impl FnMut(&Self) -> bool,
    ) -> Run<()> {
        let graph = &self.p.graph.0;
        'dispatch: loop {
            if !visit(self) {
                return Ok(());
            }
            if TRACE {
                self.report.max_marks = self.report.max_marks.max(self.marks.len());
                self.report.max_registers = self.report.max_registers.max(self.regs.len());
                self.report.max_returns = self.report.max_returns.max(self.calls.len());
            }
            let block = graph.get(self.pc).ok_or(Invalid)?;
            // Helpers may save the successor in a call, join or packet.
            // Advance before any such transfer, even on a composed edge.
            self.pc += 1;
            let (target, value) = match *block {
                Block::Copy(to, x) => (to, self.read(x)?),
                Block::Not(to, x) => (to, V::Bit(!self.read_bit(x)?)),
                Block::Binary(to @ Target(dst, _), op, x, y) => (to, 'value: {
                    if let Some(v) = self.scalar_binary(x, op, y) {
                        break 'value v.expand();
                    }
                    let mut right = self.consume(y)?;
                    let mut left = self.consume(x)?;
                    if matches!(op, Arithmetic::Eq)
                        && let Some(id) = self.comparison(&mut left, &mut right)
                    {
                        let start = self.regs.len();
                        self.regs.extend([V::Unit, left, right]);
                        self.enter(
                            dst,
                            V::Function(id),
                            id,
                            start,
                            self.boundaries,
                            CallMode::default(),
                        )?;
                        continue 'dispatch;
                    }
                    if matches!(op, Arithmetic::Add) {
                        if left.is_list() && right.is_list() {
                            self.append_lists(dst, left, right)?;
                            continue 'dispatch;
                        }
                        if left.text().is_ok() && right.text().is_ok() {
                            self.append_text(dst, left, right)?;
                            continue 'dispatch;
                        }
                    }
                    value::binary(op, left, right)?
                }),
                Block::Closure(to, function, up) => (to, 'value: {
                    if matches!(self.p.functions[function as usize].entry, Entry::Reply(_))
                        && let &[x] = up.slice(self.p)
                        && let V::Resume(k) = self.read(x)?
                    {
                        if TRACE {
                            self.report.delayed_resumes += 1;
                        }
                        break 'value V::Suspended(function, k);
                    }
                    let owners = self.lexical_owners();
                    if up.count == 0 && owners.is_empty() {
                        break 'value V::Function(function);
                    }
                    if TRACE {
                        self.report.closures += 1
                    }
                    let captures = self.gather(up)?;
                    V::Closure(
                        function,
                        Rc::new(value::Closure {
                            owners,
                            captures,
                            guard: None,
                        }),
                    )
                }),
                Block::SelectWidths(to, source, slots) => (to, {
                    let mut callee = self.read(source)?;
                    callee.select_widths(self.p, self.gather(slots)?)?;
                    if TRACE {
                        self.report.closures += 1;
                    }
                    callee
                }),
                Block::Sibling(to, leader, id) => (to, self.read(leader)?.sibling(id)?),
                Block::Primitive(to @ Target(dst, _), op, args, depth) => (to, {
                    // A closed scalar activation counts every dependency,
                    // including otherwise free forwarding functions.
                    if depth != 0
                        && self.calls.last().is_some_and(|r| r.root == SCALAR)
                        && self.depth - self.used < depth as usize
                    {
                        return Err(RuntimeError::Depth);
                    }
                    if TRACE {
                        self.report.calls += 1;
                        self.report.primitives += 1;
                    }
                    if self.native_results(dst, op, args)? {
                        continue 'dispatch;
                    }
                    self.primitive(op, args)?
                }),
                Block::Label(to) => (to, {
                    let Some(Mark::Handler { installation, .. }) = self.marks.last() else {
                        return Err(Invalid);
                    };
                    V::Label(*installation)
                }),
                Block::Format(to, x, fmt) => (
                    to,
                    self.read(x)?
                        .display(fmt.map(|i| &self.p.formats[i as usize]))?,
                ),
                Block::Width(to, id) => (to, self.width(&self.p.widths[id as usize])?),
                Block::Widen(to, x, source, comparison) => (to, {
                    let tag = match self.read(source)? {
                        V::Minimum(Base::Int) => None,
                        V::Minimum(b) => Some(b),
                        V::Width(_, tag) => tag,
                        _ => return Err(Invalid),
                    };
                    let value = self.read(x)?;
                    match (tag, &value) {
                        (Some(b), V::Small(_)) => value.widen(Some(&Shape::Number(b)))?,
                        (Some(b), V::Scalar(v)) if v.kind() != b && v.kind().below(b) => {
                            value.widen(Some(&Shape::Number(b)))?
                        }
                        (
                            Some(Base::Float),
                            V::List(..) | V::Variant(..) | V::Node(_) | V::WideNode(_),
                        ) if comparison => V::CompareReal(Rc::new(value)),
                        _ => value,
                    }
                }),
                Block::Cast(to, x, ty) => (
                    to,
                    self.consume(x)?
                        .widen(Some(&self.p.conversions[ty as usize]))?,
                ),
                Block::Build(to @ Target(dst, _), shape) => (to, {
                    let shape = &self.p.products[shape as usize];
                    if let Product::Tuple(args) = shape
                        && self.tuple_results(dst, *args)?
                    {
                        continue 'dispatch;
                    }
                    self.build(dst, shape)?
                }),
                Block::Project(to, x, projection) => (to, {
                    let key = &self.p.projections[projection as usize];
                    if let Src::Local(i) = x {
                        self.regs[self.base + i as usize].project(key)?
                    } else {
                        self.read(x)?.project(key)?
                    }
                }),
                Block::Index(to @ Target(dst, _), x, i) => (to, {
                    if self.receives(self.pc, dst, 2)
                        && !TRACE
                        && !self.debugging
                        && let Some([a, b]) = self.indexed_pair(x, i)
                    {
                        self.write(dst, V::Small(a));
                        self.regs.push(V::Small(b));
                        self.pc += 1;
                        #[cfg(test)]
                        {
                            self.report.pair_reads += 1;
                        }
                        continue 'dispatch;
                    }
                    match (x, i) {
                        (Src::Local(a), Src::Local(b)) => self.regs[self.base + a as usize].index(
                            &self.regs[self.base + b as usize],
                            &mut self.text_state.positions,
                        )?,
                        _ => self
                            .read(x)?
                            .index(&self.read(i)?, &mut self.text_state.positions)?,
                    }
                }),
                Block::Range(to, x, y, inclusive) => {
                    (to, self.read(x)?.range(&self.read(y)?, inclusive)?)
                }
                Block::OpenRange(to, x, exclude) => (to, self.read(x)?.open_range(exclude)?),
                Block::Load(to @ Target(dst, _), r) => (to, {
                    let i = self.cell(r)?;
                    // Index replaces the loaded list in the same slot.
                    // Its other operand survives the original write, so
                    // borrow both until the result has been computed.
                    if !TRACE
                        && !self.debugging
                        && let Some(&Block::Index(
                            after @ Target(out, _),
                            Src::Local(xs),
                            Src::Local(index),
                        )) = self.p.graph.0.get(self.pc)
                        && out == dst
                        && xs == dst
                        && index < dst
                        && let V::List(..) = self.regs[i]
                    {
                        let v = self.regs[i].index(
                            &self.regs[self.base + index as usize],
                            &mut self.text_state.positions,
                        )?;
                        self.pc += 1;
                        #[cfg(test)]
                        {
                            self.report.indexed_loads += 1;
                        }
                        self.deliver(after, v)?;
                        continue;
                    } else {
                        self.regs[i].clone()
                    }
                }),
                Block::Patch(to, old, x, path) => {
                    (to, self.patch(self.read(old)?, self.read(x)?, path)?)
                }
                Block::Exit(exit, x) => {
                    if exit == Exit::Delimiter
                        && x == Src::Unit
                        && !TRACE
                        && !self.debugging
                        && self.advance_range().is_some()
                    {
                        continue;
                    }
                    // Only an ordinary return discards the whole window.
                    let value = match (exit, x) {
                        (Exit::Caller, Src::Local(i)) => {
                            self.regs.swap_remove(self.base + i as usize)
                        }
                        _ => self.read(x)?,
                    };
                    self.exit_with(exit, value)?;
                    continue;
                }
                Block::Publish(i, x) => {
                    let mut v = self.read(x)?;
                    if let Some(Some(target)) = self.p.initial.get(i as usize) {
                        if matches!(v, V::Reference(_)) {
                            let pos = self.cell(x)?;
                            let initial = std::mem::replace(&mut self.regs[pos], V::Unit);
                            self.regs[pos] = initial.widen(Some(target))?;
                        } else {
                            v = v.widen(Some(target))?;
                        }
                    }
                    self.globals[i as usize] = Some(v);
                    continue;
                }
                Block::Branch(test, to) => {
                    if !self.read_bit(test)? {
                        self.pc = to
                    }
                    continue;
                }
                Block::Case(src, arm, miss) => {
                    self.case(src, &self.p.cases[arm as usize], miss)?;
                    continue;
                }
                Block::ListCase(dst, src, test, miss) => {
                    self.list_case(dst, src, test, miss)?;
                    continue;
                }
                Block::Jump(to) => {
                    self.pc = to;
                    continue;
                }
                Block::Gather(dst, args) => {
                    let values = self.gather::<[V; 4]>(args)?;
                    self.regs.truncate(self.base + dst as usize);
                    self.regs.extend(values);
                    continue;
                }
                Block::Recognize(dst, x, rule) => {
                    let text = self.read(x)?;
                    if let Some(captures) = self.p.rules[rule as usize].whole(text.text()?) {
                        self.write(dst, V::Bit(true));
                        self.regs.extend(captures.into_iter().map(V::capture));
                    } else {
                        self.write(dst, V::Bit(false))
                    }
                    continue;
                }
                Block::Argument(dst, f, x, ready) => {
                    self.pass_argument(dst, f, x, ready)?;
                    continue;
                }
                Block::Apply(dest, function, args, mode) => {
                    self.apply_block(dest, function, args, mode)?;
                    continue;
                }
                Block::Install(table, width) => {
                    self.install(table, width, 0);
                    continue;
                }
                Block::Forward(width, table, key) => {
                    self.forward(width, table, key)?;
                    continue;
                }
                Block::Write(x, newline) => {
                    self.read(x)?.show(&mut self.output)?;
                    if newline {
                        self.output.push('\n')
                    }
                    if let Some(host) = &mut self.invocation {
                        host.write(&self.output)?;
                        self.output.clear();
                    }
                    continue;
                }
                Block::Tag(dst, key, x) => {
                    let v = x.map(|src| self.read(src)).transpose()?;
                    self.tag_result(dst, key, results::Payload::Value(v))?;
                    continue;
                }
                Block::Unpack(dst, x, n) => {
                    self.unpack(dst, x, n)?;
                    continue;
                }
                Block::Replace(dst, x) => {
                    self.regs[self.base + dst as usize] = self.read(x)?;
                    continue;
                }
                Block::Push(dst, x) => {
                    let v = self.read(x)?;
                    let (items, has) = self.regs[self.base + dst as usize]
                        .push_buffer()
                        .ok_or(Invalid)?;
                    has.add(&v, items.is_empty());
                    items.push_back(v);
                    continue;
                }
                Block::Reduce(fun, acc) => {
                    self.traverse_numeric::<false>(fun, acc)?;
                    continue;
                }
                Block::Map(fun, acc) => {
                    self.traverse_numeric::<true>(fun, acc)?;
                    continue;
                }
                Block::Batch(id) => {
                    self.batch(&self.p.plans[id as usize])?;
                    continue;
                }
                Block::Bounds => {
                    self.skip_silent_loop()?;
                    continue;
                }
                Block::StepFields(position, fields, width, end) => {
                    self.step_fields(position, fields, width, end)?;
                    continue;
                }
                Block::Step(dst, seq, i, end) => {
                    let V::Small(i) = self.read(i)? else {
                        return Err(Invalid);
                    };
                    let seq = self.read(seq)?;
                    let item = if !TRACE
                        && !self.debugging
                        && let Some(rows) = seq.pair_rows()
                    {
                        rows.get(i as usize).map(|row| self.pair_item(row))
                    } else {
                        seq.step(i as usize)?
                    };
                    if let Some(x) = item {
                        self.write(dst, x);
                    } else {
                        self.pc = end;
                    }
                    continue;
                }
                Block::Open(dst, x) => {
                    self.serial += 1;
                    self.write(dst, self.read(x)?);
                    self.regs.push(V::Reference(self.serial));
                    self.push(Mark::State {
                        position: self.base + dst as usize,
                        identity: self.serial,
                    });
                    continue;
                }
                Block::Close(n) => {
                    for _ in 0..n {
                        if !matches!(self.pop(), Some(Mark::State { .. })) {
                            return Err(Invalid);
                        }
                    }
                    continue;
                }
                Block::Store(r, x, path) => {
                    self.store(r, x, path)?;
                    continue;
                }
                Block::Request(dst, key, Some(target), x) => {
                    let V::Label(label) = self.read(target)? else {
                        return Err(Invalid);
                    };
                    self.addressed(dst, key, label, self.read(x)?)?;
                    continue;
                }
                Block::Request(dst, key, None, x) => {
                    self.send(dst, key, self.read(x)?, 0)?;
                    continue;
                }
                Block::Throw(dst, x) => {
                    let V::Variant(data, _) = self.read(x)? else {
                        return Err(Invalid);
                    };
                    let (tag, payload) = Rc::unwrap_or_clone(data);
                    self.send(
                        dst,
                        tag.error.ok_or(Invalid)?,
                        payload.unwrap_or(V::Unit),
                        0,
                    )?;
                    continue;
                }
                Block::Invalid => return Err(Invalid),
                Block::Halt => return Ok(()),
            };
            self.deliver(target, value)?;
        }
    }

    // A branch still receives the predicate in the window. It may be
    // the value of a short-circuit expression on either edge.
    #[inline(always)]
    fn deliver(&mut self, Target(dst, next): Target, value: V) -> Run<()> {
        if !TRACE && !self.debugging {
            match next {
                Next::Bind => (),
                // A restored prefix must not contain the skipped binding.
                // Handler and join widths are relative to their own base.
                Next::Exit(Exit::Delimiter)
                    if !matches!(self.marks.last(),
                        Some(Mark::Handler { at, width, .. } | Mark::Join { at, width, .. })
                        if at.base + *width as usize <= self.base + dst as usize) => {}
                Next::Exit(exit) => return self.exit_with(exit, value),
                Next::Jump(pc) => self.pc = pc as usize,
                Next::Branch(miss) => {
                    let V::Bit(b) = value else {
                        return Err(Invalid);
                    };
                    self.pc = if b { self.pc + 1 } else { miss as usize };
                }
            }
        }
        self.write(dst, value);
        Ok(())
    }

    #[inline]
    pub(super) fn exit_with(&mut self, exit: Exit, value: V) -> Run<()> {
        match exit {
            Exit::Caller => self.returned(value),
            Exit::Delimiter => self.leave(value),
        }
    }
}
