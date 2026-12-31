//! The register window is the argument vector of the current block.
//! Publish exactly once, either by passing a value to its continuation
//! or by transferring the window itself (calls, effects, multiple results).
use super::*;
use graph::{Block, Next, Request};

impl<'a, const TRACE: bool> Machine<'a, TRACE> {
    pub(in super::super) fn execute_graph(
        &mut self,
        mut visit: impl FnMut(&Self) -> bool,
    ) -> Run<()> {
        let graph = &self.p.graph.0;
        loop {
            if !visit(self) {
                return Ok(());
            }
            if TRACE {
                self.report.max_marks = self.report.max_marks.max(self.marks.len());
                self.report.max_registers = self.report.max_registers.max(self.regs.len());
                self.report.max_returns = self.report.max_returns.max(self.calls.len());
            }
            let block = *graph.get(self.pc).ok_or(Invalid)?;
            // Helpers may save the successor in a call, join or packet.
            // Advance before any such transfer, even on a composed edge.
            self.pc += 1;
            match block {
                Block::Bind(dst, def, next) => {
                    self.define(dst, def, next)?;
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
                }
                Block::Branch(test, to) => {
                    if !self.read_bit(test)? {
                        self.pc = to
                    }
                }
                Block::Case(src, arm, miss) => {
                    self.case(src, &self.p.cases[arm as usize], miss)?;
                }
                Block::ListCase(dst, src, test, miss) => {
                    self.list_case(dst, src, test, miss)?;
                }
                Block::Jump(to) => {
                    self.pc = to;
                }
                Block::Gather(dst, args) => {
                    let values = self.gather::<[V; 4]>(args)?;
                    self.regs.truncate(self.base + dst as usize);
                    self.regs.extend(values);
                }
                Block::Recognize(dst, x, rule) => {
                    let text = self.read(x)?;
                    if let Some(captures) = self.p.rules[rule as usize].whole(text.text()?) {
                        self.write(dst, V::Bit(true));
                        self.regs.extend(captures.into_iter().map(V::capture));
                    } else {
                        self.write(dst, V::Bit(false))
                    }
                }
                Block::Argument(dst, f, x, ready) => {
                    let callee = self.read(f)?;
                    let value = self.consume(x)?;
                    if !TRACE
                        && !self.debugging
                        && ready
                        && let Some((result, resume)) =
                            self.adjacent_application(dst, f, &callee, &value)
                    {
                        #[cfg(test)]
                        {
                            self.report.strict_calls += 1;
                        }
                        self.write(dst, result);
                        self.pc = resume;
                        continue;
                    }
                    let delayed = callee.delayed(self.p);
                    drop(callee);
                    match (delayed, ready) {
                        (true, true) => self.write(dst, V::Ready(Rc::new(value))),
                        (false, false) => {
                            self.call(dst, value, Args::default(), CallMode::default())?
                        }
                        _ => self.write(dst, value),
                    }
                }
                Block::Apply(dest, function, args, CallMode { tail, edge }) => {
                    // A register can hold the same closed function as a
                    // literal call target. Closures and transported functions
                    // still enter via call.
                    let callee = self.consume(function)?;
                    if let V::Function(id) = callee
                        && edge == Edge::Ordinary
                        && let f = &self.p.functions[id as usize]
                        && f.arity == args.count as usize
                        && let Some(target) = self.strict_target(id, f, tail)
                        && self.used <= self.depth
                        && self.calls.last().is_none_or(|r| r.root != SCALAR)
                    {
                        if f.numeric && self.numeric(dest, id, &[], args, tail).is_some() {
                            if TRACE {
                                self.report.strict_calls += 1;
                            }
                            continue;
                        }
                        match *args.slice(self.p) {
                            [x] => {
                                let x = self.consume(x)?;
                                self.strict(dest, id, target, [x], tail)?;
                            }
                            [x, y] => {
                                let xs = [self.consume(x)?, self.consume(y)?];
                                self.strict(dest, id, target, xs, tail)?;
                            }
                            [x, y, z] => {
                                let xs = [self.consume(x)?, self.consume(y)?, self.consume(z)?];
                                self.strict(dest, id, target, xs, tail)?;
                            }
                            [x, y, z, w] => {
                                let xs = [
                                    self.consume(x)?,
                                    self.consume(y)?,
                                    self.consume(z)?,
                                    self.consume(w)?,
                                ];
                                self.strict(dest, id, target, xs, tail)?;
                            }
                            _ => unreachable!("strict arity"),
                        }
                        continue;
                    }
                    self.call(dest, callee, args, CallMode { tail, edge })?;
                }
                Block::Install(table, width) => {
                    self.install(table, width, 0);
                }
                Block::Forward(width, table, key) => {
                    self.forward(width, table, key)?;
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
                }
                Block::Tag(dst, key, x) => {
                    let v = x.map(|src| self.read(src)).transpose()?;
                    self.tag_result(dst, key, results::Payload::Value(v))?;
                }
                Block::Unpack(dst, x, n) => {
                    self.unpack(dst, x, n)?;
                }
                Block::Replace(dst, x) => {
                    self.regs[self.base + dst as usize] = self.read(x)?;
                }
                Block::Push(dst, x) => {
                    let v = self.read(x)?;
                    let (items, has) = self.regs[self.base + dst as usize]
                        .push_buffer()
                        .ok_or(Invalid)?;
                    has.add(&v, items.is_empty());
                    items.push_back(v);
                }
                Block::Reduce(fun, acc) => {
                    self.traverse_numeric::<false>(fun, acc)?;
                }
                Block::Map(fun, acc) => {
                    self.traverse_numeric::<true>(fun, acc)?;
                }
                Block::Batch(id) => {
                    self.batch(&self.p.plans[id as usize])?;
                }
                Block::Bounds => {
                    self.skip_silent_loop()?;
                }
                Block::StepFields(position, fields, width, end) => {
                    self.step_fields(position, fields, width, end)?;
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
                }
                Block::Open(dst, x) => {
                    self.serial += 1;
                    self.write(dst, self.read(x)?);
                    self.regs.push(V::Reference(self.serial));
                    self.push(Mark::State {
                        position: self.base + dst as usize,
                        identity: self.serial,
                    });
                }
                Block::Close(n) => {
                    for _ in 0..n {
                        if !matches!(self.pop(), Some(Mark::State { .. })) {
                            return Err(Invalid);
                        }
                    }
                }
                Block::Store(r, x, path) => {
                    self.store(r, x, path)?;
                }
                Block::Request(dst, request) => match request {
                    Request::Addressed(key, target, x) => {
                        let V::Label(label) = self.read(target)? else {
                            return Err(Invalid);
                        };
                        self.addressed(dst, key, label, self.read(x)?)?;
                    }
                    Request::Send(key, x) => {
                        self.send(dst, key, self.read(x)?, 0)?;
                    }
                    Request::Throw(x) => {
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
                    }
                },
                Block::Invalid => return Err(Invalid),
                Block::Halt => return Ok(()),
            }
        }
    }

    // A branch still receives the predicate in the window. It may be
    // the value of a short-circuit expression on either edge.
    #[inline(always)]
    pub(super) fn deliver(&mut self, dst: u32, next: Next, value: V) -> Run<()> {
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
