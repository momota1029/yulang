//! A call uses the top of the register vector to stage its arguments.
//! Truncating first would overwrite a live callee or a later argument.
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn primitive(&mut self, op: Builtin, args: Args) -> Run<V> {
        // RegisterLoops.division, miss. Preserve both operands for the
        // original zero diagnostic or an overflowing signed quotient.
        if let Builtin::Native(native) = op
            && let Some(kind) = real::IntegerDivision::primitive(native)
            && let &[x, y] = args.slice(self.p)
            && let Some(direct::Word::Int(a)) = self.number_operand(x)
            && let Some(direct::Word::Int(b)) = self.number_operand(y)
            && let Some(result) = kind.checked(a, b)
        {
            return Ok(V::Small(result));
        }
        if let Builtin::Native(primitive::Op::Slice) = op
            && let &[s, x, y] = args.slice(self.p)
            && let Some(direct::Word::Int(lo)) = self.number_operand(x)
            && let Some(direct::Word::Int(hi)) = self.number_operand(y)
        {
            return self.read(s)?.slice(&mut self.text_state.positions, lo, hi);
        }
        if let Builtin::Native(primitive::Op::SliceRange) = op
            && let &[s, x] = args.slice(self.p)
        {
            return self
                .read(s)?
                .index_range(&self.read(x)?, &mut self.text_state.positions);
        }
        let p = self.p;
        self.primitive_inputs(args, |values, state| op.run(p, values, state))
    }

    #[inline]
    pub(super) fn primitive_inputs(
        &mut self,
        args: Args,
        run: impl FnOnce(&[V], &mut primitive::TextState) -> Run<V>,
    ) -> Run<V> {
        match *args.slice(self.p) {
            [Src::Local(i)] => run(
                std::slice::from_ref(&self.regs[self.base + i as usize]),
                &mut self.text_state,
            ),
            [x] => run(&[self.read(x)?], &mut self.text_state),
            [x, y] => run(&[self.read(x)?, self.read(y)?], &mut self.text_state),
            [x, y, z] => run(
                &[self.read(x)?, self.read(y)?, self.read(z)?],
                &mut self.text_state,
            ),
            _ => Err(Invalid),
        }
    }

    // Lexical parents come from the current closure. Looking through
    // the dynamic stack here would also capture the caller of a callback.
    pub(super) fn lexical_owners(&self) -> value::Owners {
        let Some(frame) = self.calls.last() else {
            return Box::default();
        };
        let inherited = match self.regs.get(self.base) {
            Some(V::Closure(_, f)) => &*f.owners,
            _ => &[],
        };
        if frame.local.1 == 0 {
            return inherited.into();
        }
        let mut ids = Vec::with_capacity(inherited.len() + 1);
        ids.extend_from_slice(inherited);
        ids.push(frame.local);
        ids.into_boxed_slice()
    }

    fn partially_apply(
        &mut self,
        dest: u32,
        callee: V,
        start: usize,
        boundary: usize,
        prior: value::Owners,
    ) -> Run<()> {
        let args = self.regs.split_off(start + 1).into_boxed_slice();
        let here = self.lexical_owners();
        let owners = if here.is_empty() || here == prior {
            prior
        } else if prior.is_empty() {
            here
        } else {
            let mut all = prior.into_vec();
            all.extend_from_slice(&here);
            all.into_boxed_slice()
        };
        let part = V::Partial(Rc::new(Partial {
            callee,
            args,
            owners,
        }));
        let result = self.unwind(part, self.boundaries - boundary)?;
        self.write(dest, result);
        Ok(())
    }

    // RegisterCalls.owner_first. Reinstalling a live id above a
    // handler would end a search before reaching its real activation.
    fn enter_owners(&mut self, owners: &[(usize, usize)]) {
        for &(start, n) in owners {
            if self.boundaries == self.crossings {
                self.push(Mark::Activate(start, n));
                continue;
            }
            for id in start..start + n {
                if !self
                    .marks
                    .iter()
                    .rev()
                    .any(|m| matches!(*m, Mark::Activate(i, len) if (i..i+len).contains(&id)))
                {
                    self.push(Mark::Activate(id, 1));
                }
            }
        }
    }

    // The caller has already checked saturation and an ordinary edge.
    // A charged function can still have a free edge back to the same
    // root. No activation from the old window survives as a new local.
    #[inline]
    pub(super) fn strict_target(&self, id: u32, f: &Function, tail: bool) -> Option<u32> {
        if f.strict.is_some() {
            return f.strict;
        }
        if !tail
            || self.debugging
            || !(1..=4).contains(&f.arity)
            || f.erased | f.delayed != 0
            || !matches!(f.entry, Entry::Code)
            || self.calls.last()?.root != id
        {
            return None;
        }
        let mode = CallMode {
            tail,
            edge: Edge::Ordinary,
        };
        (f.enter(self.p, id, Some(id), mode) == (0, id)).then_some(id)
    }

    // An ordinary, saturated strict call with no protection or depth
    // charge writes directly into the destination window. Snapshot
    // every actual first, including those already inside that window.
    pub(super) fn strict<const N: usize>(
        &mut self,
        dest: u32,
        function: u32,
        target: u32,
        args: [V; N],
        tail: bool,
    ) -> Run<()> {
        // A function-valued input with an open grant needs no protection.
        // Forwarders may install other grants before reaching the target.
        if args.iter().enumerate().any(|(i, x)| {
            x.mobile()
                && (function != target
                    || !matches!(
                        self.p.permissions[self.p.functions[function as usize].grants + i],
                        Permission::Glob
                    ))
        }) {
            let start = self.regs.len();
            self.regs.push(V::Unit);
            self.regs.extend(args);
            return self.enter(
                dest,
                V::Function(function),
                function,
                start,
                self.boundaries,
                CallMode {
                    tail,
                    edge: Edge::Ordinary,
                },
            );
        }
        if TRACE {
            self.report.calls += 1;
            self.report.strict_calls += 1;
            self.report.tails += usize::from(tail);
        }
        let local = (self.activation + 1, 0);
        if tail {
            let frame = self.calls.last_mut().ok_or(Invalid)?;
            frame.root = target;
            frame.local = local;
        } else {
            self.calls.push(Return {
                pc: self.pc,
                width: dest,
                root: target,
                cost: 0,
                boundaries: 0,
                local,
            });
            self.base += dest as usize;
        }
        self.regs.truncate(self.base);
        self.regs.push(V::Function(target));
        self.regs.extend(args);
        self.pc = self.p.functions[target as usize].pc;
        // Count tail calls only after a scan has advanced several
        // elements. Once hot it can take over at the first suffix.
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        if !TRACE
            && tail
            && !self.debugging
            && let Some(&Instr::ListCase(_, Src::Local(i), ListTest::Exact(0), _)) =
                self.p.code.get(self.pc)
            && let Some(V::List(skip, _)) = self.regs.get(self.base + i as usize)
            && (*skip >= 4
                || *skip == 1 && self.lanes.as_ref().is_some_and(|e| e.lists.ready(target)))
        {
            return self.list_cycle(false);
        }
        Ok(())
    }

    pub(super) fn call(&mut self, dest: u32, mut f: V, args: Args, mode: CallMode) -> Run<()> {
        let tail = mode.tail;
        // The raw continuation has exactly one strict argument and
        // introduces no crossing. A transported call still unwraps below.
        if args.count == 1
            && let V::Resume(k) = f
        {
            let v = self.consume(args.slice(self.p)[0])?;
            return self.resume(dest, k, v, 0, tail);
        }
        // A closed, transparent constructor consumes all its arguments
        // in the caller. Keep the ordinary entry when the caller charges
        // even non-recursive functions against the scalar depth budget.
        if let V::Function(id) = f
            && let fun = &self.p.functions[id as usize]
            && matches!(fun.entry, Entry::Structure(_) | Entry::Variant(_))
            && mode.edge == Edge::Ordinary
            && self.used <= self.depth
            && !self.debugging
            && args.count as usize == fun.arity
            && let (0, _) = fun.enter(self.p, id, self.calls.last().map(|r| r.root), mode)
        {
            if TRACE {
                self.report.calls += 1;
            }
            match fun.entry {
                Entry::Variant(tag) => {
                    let mut fields = value::TagFields::with_capacity(fun.arity);
                    for &src in args.slice(self.p) {
                        fields.push(self.consume(src)?);
                    }
                    self.tag_result(dest, tag, results::Payload::Fields(fields))?;
                }
                Entry::Structure(layout) => {
                    let mut fields = Vec::with_capacity(fun.arity);
                    for &src in args.slice(self.p) {
                        fields.push(self.consume(src)?);
                    }
                    self.write(dest, self.structure(layout, fields));
                }
                _ => unreachable!(),
            }
            return Ok(());
        }
        if mode.edge == Edge::Ordinary
            && let Some((id, up)) = match &f {
                V::Function(id) => Some((*id, &[][..])),
                V::Closure(id, c) if c.guard.is_none() => Some((*id, c.captures.as_slice())),
                _ => None,
            }
            && let fun = &self.p.functions[id as usize]
            && fun.numeric
            && args.count as usize == fun.arity
            && self.used <= self.depth
            && self.calls.last().is_none_or(|r| r.root != SCALAR)
            && self.numeric(dest, id, up, args, tail).is_some()
        {
            return Ok(());
        }
        let start = self.regs.len();
        self.regs.push(V::Unit);
        for &src in args.slice(self.p) {
            let actual = self.consume(src)?;
            self.regs.push(actual);
        }
        let boundary = self.boundaries;
        loop {
            match f {
                V::Function(id) => return self.enter(dest, f, id, start, boundary, mode),
                V::Closure(id, ref fun) => {
                    self.enter_owners(&fun.owners);
                    if let Some(edge) = fun.guard {
                        debug_assert_eq!(args.count, 0);
                        self.push(Mark::Cross(edge, 1, 1));
                    }
                    return self.enter(dest, f, id, start, boundary, mode);
                }
                V::Ready(value) if args.count == 0 => {
                    let v = self.unwind(Rc::unwrap_or_clone(value), self.boundaries - boundary)?;
                    self.write(dest, v);
                    return Ok(());
                }
                V::Suspended(id, k) if args.count == 0 => {
                    let Entry::Reply(x) = self.p.functions[id as usize].entry else {
                        return Err(Invalid);
                    };
                    return self.resume(dest, k, self.read(x)?, self.boundaries - boundary, tail);
                }
                V::Resume(k) if args.count == 1 => {
                    let v = self.regs.pop().ok_or(Invalid)?;
                    return self.resume(dest, k, v, self.boundaries - boundary, tail);
                }
                V::Constructor(id) if args.count == 1 => {
                    let arg = self.regs.pop().ok_or(Invalid)?;
                    let label = self.p.tags[id as usize].clone();
                    let v = V::tagged(label, Some(arg));
                    let v = self.unwind(v, self.boundaries - boundary)?;
                    self.write(dest, v);
                    return Ok(());
                }
                V::Operation(id) if args.count == 1 => {
                    let v = self.regs.pop().ok_or(Invalid)?;
                    return self.send(dest, id as usize, v, self.boundaries - boundary);
                }
                V::Crossed(pair, _) => {
                    let (run, inner) = Rc::unwrap_or_clone(pair);
                    for x in &mut self.regs[start + 1..] {
                        run.incoming(x);
                    }
                    self.push(Mark::Cross(run.first, run.len, run.stride));
                    f = inner;
                }
                V::Partial(part) => {
                    let Partial {
                        callee,
                        args,
                        owners,
                    } = Rc::unwrap_or_clone(part);
                    self.regs.splice(start + 1..start + 1, args.into_vec());
                    let id = callee.function().ok_or(Invalid)?;
                    if self.regs.len() - start - 1 < self.p.functions[id as usize].arity {
                        return self.partially_apply(dest, callee, start, boundary, owners);
                    }
                    self.enter_owners(&owners);
                    f = callee;
                }
                _ => return Err(Invalid),
            }
        }
    }

    pub(super) fn enter(
        &mut self,
        dest: u32,
        callee: V,
        id: u32,
        start: usize,
        boundary: usize,
        mode: CallMode,
    ) -> Run<()> {
        let mut mode = mode;
        if mode.edge == Edge::Conditional && self.p.reentries.contains(&(self.pc, id)) {
            mode.edge = Edge::Invoke;
        }
        let tail = mode.tail;
        let fun = &self.p.functions[id as usize];
        let count = self.regs.len() - start - 1;
        if count < fun.arity {
            return self.partially_apply(dest, callee, start, boundary, Box::default());
        }
        if count != fun.arity {
            return Err(Invalid);
        }
        // All primitive arguments are strict and transparent. They
        // already occupy consecutive slots, including after partial
        // application. Honor crossings before returning the result.
        if let Entry::Primitive(op) = fun.entry {
            if TRACE {
                self.report.calls += 1
            }
            let answer = op.run(self.p, &self.regs[start + 1..], &mut self.text_state)?;
            let answer = self.unwind(answer, self.boundaries - boundary)?;
            self.write(dest, answer);
            return Ok(());
        }
        // Try a pure recursive constructor path only after application
        // is complete. A failed read must leave the argument window intact.
        if !TRACE
            && !self.debugging
            && count == 2
            && mode.edge == Edge::Ordinary
            && matches!(fun.entry, Entry::Code)
            && matches!(self.p.code[fun.pc], Instr::Case(..))
            && self.calls.last().is_none_or(|r| r.root != SCALAR)
            && let Some(change) = self.rebuild(id, mode, &self.regs[start + 1..])
        {
            #[cfg(test)]
            {
                self.report.rebuilt += 1;
            }
            let root = std::mem::replace(&mut self.regs[start + change.input], V::Unit);
            // When the continuation consists solely of returning this
            // result, release the obsolete argument before checking
            // ownership. No pending argument crossing may be skipped.
            if mode.tail
                && self.boundaries == boundary
                && !self.calls.is_empty()
                && matches!(self.p.code.get(self.pc),Some(Instr::Return(Src::Local(i)|Src::Take(i))) if *i==dest)
            {
                self.regs.truncate(self.base);
                return self.returned(change.apply(self.p, root));
            }
            let answer = self.unwind(change.apply(self.p, root), self.boundaries - boundary)?;
            self.write(dest, answer);
            return Ok(());
        }
        // The same entry handles a direct call and the final argument
        // of a partial application. Keep debugger stops and observations
        // on the ordinary instruction stream.
        if !TRACE
            && !self.debugging
            && let Entry::Ordered(plan) = fun.entry
            && mode.edge == Edge::Ordinary
            && self.calls.last().is_none_or(|r| r.root != SCALAR)
            && let Some(value) = self.ordered(plan, &self.regs[start + 1..])
        {
            let answer = self.unwind(value, self.boundaries - boundary)?;
            self.write(dest, answer);
            return Ok(());
        }
        let caller = self.regs.get(self.base).and_then(V::function);
        let (cost, root) = fun.enter(self.p, id, self.calls.last().map(|r| r.root), mode);
        if self.used > self.depth - cost {
            return Err(RuntimeError::Depth);
        }
        self.used += cost;
        if TRACE {
            self.report.calls += 1
        }
        self.regs[start] = callee;
        let base = if tail {
            self.base
        } else {
            self.base + dest as usize
        };
        // Move before protecting the arguments. Releasing dead slots
        // makes a freshly constructed closure unique again. Increasing
        // addresses keep every unread argument intact when windows overlap.
        if base != start {
            for i in 0..=count {
                self.regs.swap(base + i, start + i);
            }
            self.regs.truncate(base + count + 1);
        }
        // Argument protection is the only source of activations in
        // this loop. Tail calls keep pending exits but replace the
        // lexical range used to close over the new function's body.
        let initial = self.activation;
        let mut immediate = None;
        for i in 0..count {
            let p = base + i + 1;
            if fun.erased & (1 << i) != 0 {
                self.regs[p] = V::Unit;
                continue;
            }
            let grant = fun.grants + i;
            let protected = !matches!(self.p.permissions[grant], Permission::Glob);
            if fun.delayed & (1 << i) != 0
                && let Entry::Handle(table) = fun.entry
                && let V::Suspended(_, k) = &self.regs[p]
                && k.skip == count + 1
            {
                let V::Suspended(job, k) = std::mem::replace(&mut self.regs[p], V::Unit) else {
                    unreachable!()
                };
                let Entry::Reply(x) = self.p.functions[job as usize].entry else {
                    return Err(Invalid);
                };
                immediate = Some((table, k, x, protected.then(|| self.activate(grant))));
                continue;
            }
            if self.regs[p].mobile() && protected {
                if fun.delayed != 0 && self.regs[p].internal_queue(self.p, id) && caller == Some(id)
                {
                    continue;
                }
                let t = self.activate(grant);
                // A suspended expression is a nullary closure. It has no
                // inverse argument crossing when forced. A second (or
                // shared) guard still uses the ordinary transport value.
                if fun.delayed & (1 << i) != 0
                    && let V::Closure(id, job) = &mut self.regs[p]
                    && self.p.functions[*id as usize].arity == 0
                    && let Some(job) = Rc::get_mut(job)
                    && job.guard.is_none()
                {
                    job.guard = Some(t);
                } else {
                    let x = std::mem::replace(&mut self.regs[p], V::Unit);
                    self.regs[p] = x.protect(t, &self.p.tag_permissions);
                }
            }
        }
        let local = (initial + 1, self.activation - initial);
        let boundaries = self.boundaries - boundary;
        if tail {
            let frame = self.calls.last_mut().ok_or(Invalid)?;
            frame.cost += cost;
            frame.root = root;
            frame.boundaries += boundaries;
            frame.local = local;
            if TRACE {
                self.report.tails += 1
            }
        } else {
            self.calls.push(Return {
                pc: self.pc,
                width: dest,
                root,
                cost,
                boundaries,
                local,
            });
        }
        self.base = base;
        self.pc = fun.pc;
        if !TRACE
            && !self.marks.is_empty()
            && matches!(self.p.code.get(self.pc), Some(Instr::Send(2, _, Src::Unit)))
            && self.state_loop(id)?
        {
            return Ok(());
        }
        if let Some((table, k, x, guard)) = immediate {
            self.install(table, k.skip as u32, 0);
            if let Some(t) = guard {
                self.push(Mark::Cross(t, 1, 1));
            }
            if TRACE {
                self.report.forced_resumes += 1;
                self.report.tail_resumes += 1;
            }
            return self.restore_packet(
                k,
                self.read(x)?,
                self.origin(),
                usize::from(guard.is_some()),
            );
        }
        if fun.charged && fun.delayed == 0 && !self.debugging {
            if !TRACE
                && matches!(mode.edge, Edge::Ordinary | Edge::Scalar | Edge::Invoke)
                && caller != Some(id)
                && let Some(value) = self.ssa_recursion(id)
            {
                return value;
            }
            if !TRACE
                && mode.edge == Edge::Ordinary
                && caller != Some(id)
                && let Some(Instr::Case(Src::Local(i), ..)) = self.p.code.get(self.pc)
                && let Some(outcome) = self.walk(id, *i)
            {
                #[cfg(test)]
                {
                    self.report.walks += 1;
                }
                return outcome;
            }
            self.direct()?;
        }
        Ok(())
    }

    fn activate(&mut self, grant: usize) -> Transport {
        self.activation += 1;
        self.push(Mark::Activate(self.activation, 1));
        Transport {
            edge: Crossing::Guard(self.activation),
            grant,
        }
    }

    pub(super) fn unwind(&mut self, mut value: V, mut count: usize) -> Run<V> {
        while count > 0 {
            match self.pop().ok_or(Invalid)? {
                Mark::Cross(edge, n, stride) => {
                    let take = count.min(n);
                    if value.mobile() {
                        value = value.transported(value::GuardRun {
                            first: edge,
                            len: take,
                            stride,
                        });
                    }
                    if take < n {
                        self.push(Mark::Cross(edge.at(take * stride), n - take, stride));
                    }
                    count -= take;
                }
                Mark::Activate(first, n) => {
                    let take = count.min(n);
                    value = value.released(first + n - take, first + n);
                    if take < n {
                        self.push(Mark::Activate(first, n - take));
                    }
                    count -= take;
                }
                _ => return Err(Invalid),
            }
        }
        Ok(value)
    }
}
