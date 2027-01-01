//! Columns index live installations, never ordinary return addresses.
//! Each packet owns only the part of the dynamic context above the cut.
//! A Join replaces the selected delimiter on each shallow resumption.
use super::*;
mod advance;
mod forward;
mod guards;
mod induction;
mod scalar;
mod shallow;

impl Mark {
    fn rebase(mut self, from: Origin, to: Origin) -> Self {
        match &mut self {
            Self::Handler { at, .. } | Self::Join { at, .. } => {
                at.base = at.base - from.base + to.base;
                at.calls = at.calls - from.calls + to.calls;
                at.used = at.used - from.used + to.used;
            }
            Self::State { position, .. } => *position = *position - from.base + to.base,
            _ => (),
        }
        self
    }
}

impl Return {
    // Returning from the first callee immediately transfers control to
    // the delimiter. No instruction can observe the preserved prefix.
    pub(super) fn leaves(self, p: &Program, width: u32) -> bool {
        self.width == width && matches!(p.code[self.pc],Instr::Leave(Src::Local(w)) if w==width)
    }
}

const ZERO: Origin = Origin {
    base: 0,
    calls: 0,
    used: 0,
};

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn install(&mut self, table: usize, width: u32, loop_retries: u8) {
        self.regs.truncate(self.base + width as usize);
        self.serial += 1;
        self.push(Mark::Handler {
            at: self.origin(),
            table,
            width,
            installation: self.serial,
            loop_retries,
        });
    }

    pub(super) fn push(&mut self, mark: Mark) {
        match mark {
            Mark::Handler { table, .. } => {
                for arm in &self.p.handlers[table].arms {
                    self.columns[arm.operation].push(self.positions.len());
                }
                self.positions.push(self.marks.len());
            }
            Mark::Activate(first, n) => {
                self.boundaries += n;
                if let Some(Mark::Activate(start, len)) = self.marks.last_mut()
                    && *start + *len == first
                {
                    *len += n;
                    return;
                }
            }
            Mark::Cross(t, n, stride) => {
                self.boundaries += n;
                self.crossings += n;
                if let Permission::Only(keys) = &self.p.permissions[t.grant] {
                    for &parent in keys {
                        self.allowed[parent as usize] += n;
                    }
                }
                // A rejected choice may skip an activation number.
                // Merge only if the complete run is an exact progression.
                if let Crossing::Guard(first) = t.edge
                    && let Some(Mark::Cross(old, len, gap)) = self.marks.last_mut()
                    && let Crossing::Guard(next) = old.edge
                    && old.grant == t.grant
                    && next > first
                {
                    let step = if n > 1 { stride } else { next - first };
                    if (*len == 1 || *gap == step) && step.checked_mul(n) == Some(next - first) {
                        *old = t;
                        *len += n;
                        *gap = step;
                        return;
                    }
                }
            }
            _ => (),
        }
        self.marks.push(mark);
    }

    pub(super) fn pop(&mut self) -> Option<Mark> {
        let mark = self.marks.pop()?;
        match mark {
            Mark::Handler { table, .. } => self.remove_last_handler(self.marks.len(), table),
            Mark::Activate(_, n) => self.boundaries -= n,
            Mark::Cross(t, n, _) => {
                self.boundaries -= n;
                self.crossings -= n;
                if let Permission::Only(keys) = &self.p.permissions[t.grant] {
                    for &parent in keys {
                        self.allowed[parent as usize] -= n;
                    }
                }
            }
            _ => (),
        }
        Some(mark)
    }

    fn remove_last_handler(&mut self, i: usize, table: usize) {
        for arm in &self.p.handlers[table].arms {
            let removed = self.columns[arm.operation].pop();
            debug_assert_eq!(removed, Some(self.positions.len() - 1));
        }
        let position = self.positions.pop();
        debug_assert_eq!(position, Some(i));
    }

    fn scan(&self, key: usize, limit: usize) -> Option<usize> {
        let mut visible = Visibility::default();
        for (i, mark) in self.marks.iter().enumerate().rev() {
            match *mark {
                Mark::Handler { table, .. }
                    if i < limit
                        && self.p.handlers[table]
                            .arms
                            .iter()
                            .any(|a| a.operation == key) =>
                {
                    if visible.offer(i) {
                        break;
                    }
                }
                Mark::Activate(first, n) => {
                    for id in (first..first + n).rev() {
                        visible.activate(id)
                    }
                }
                Mark::Cross(t, n, stride)
                    if !self.p.permissions[t.grant].allows(self.p.parents[key]) =>
                {
                    for j in 0..n {
                        visible.callback(t.at(j * stride).edge);
                    }
                }
                _ => (),
            }
        }
        visible.select()
    }

    pub(super) fn unrestricted(&self, key: usize) -> bool {
        self.crossings == self.allowed[self.p.parents[key] as usize]
    }

    fn nearest(&self, key: usize) -> Option<usize> {
        self.columns[key].last().map(|&rank| self.positions[rank])
    }

    // Scheduling hint only. A plan can outlive the current installation.
    // The actual SSA binding must still check lookup, crossings and depth.
    pub(super) fn direct_response(&self, key: usize) -> bool {
        let Some(i) = self.nearest(key) else {
            return false;
        };
        let Mark::Handler { table, .. } = self.marks[i] else {
            return false;
        };
        self.p.handlers[table]
            .arms
            .iter()
            .find(|a| a.operation == key && a.keep)
            .and_then(|a| a.transfer)
            .is_some_and(|id| !self.p.transfers[id as usize].retained)
    }

    // A handler that does not bind a continuation cannot inspect the
    // omitted suffix. The actual cut and arm still run in the VM.
    pub(super) fn abortive_table(&self, key: usize) -> Option<usize> {
        let i = self.nearest(key)?;
        if !self.unrestricted(key) && self.restricted(key, i) != Some(i) {
            return None;
        }
        let Mark::Handler { table, .. } = self.marks[i] else {
            return None;
        };
        let arm = self.p.handlers[table]
            .arms
            .iter()
            .find(|a| a.operation == key)?;
        (!arm.keep
            && matches!(
                self.p.ports[key].argument,
                None | Some(Shape::Number(Base::Int))
            ))
        .then_some(table)
    }

    fn find(&mut self, key: usize) -> Run<usize> {
        if TRACE {
            self.report.requests += 1
        }
        let target = if self.unrestricted(key) {
            let candidate = self.nearest(key);
            if TRACE {
                self.report.indexed += 1;
                if self.scan(key, self.marks.len()) != candidate {
                    return Err(Invalid);
                }
            }
            candidate
        } else {
            if TRACE {
                self.report.scanned += 1;
                self.scan(key, self.marks.len())
            } else {
                self.nearest(key).and_then(|i| self.restricted(key, i))
            }
        };
        target.ok_or(RuntimeError::Unhandled(key))
    }

    // RegisterCalls.label_search. An explicit label is a capability
    // for a particular installation, independent of nearer handlers.
    pub(super) fn addressed(&mut self, dest: u32, key: usize, label: usize, payload: V) -> Run<()> {
        let at = |i: usize| matches!(self.marks[i],Mark::Handler{installation,..} if installation==label);
        let hit = self.columns[key]
            .iter()
            .rev()
            .map(|&rank| self.positions[rank])
            .find(|&i| at(i));
        if TRACE {
            self.report.requests += 1;
            self.report.indexed += 1;
            let scan=(0..self.marks.len()).rev().find(|&i|matches!(self.marks[i],
                Mark::Handler{table,installation,..} if installation==label&&self.p.handlers[table].arms.iter().any(|a|a.operation==key)));
            if hit != scan {
                return Err(Invalid);
            }
        }
        self.cut(
            hit.ok_or(RuntimeError::Unhandled(key))?,
            dest,
            key,
            payload,
            0,
        )
    }

    pub(super) fn send(&mut self, dest: u32, key: usize, payload: V, boundaries: usize) -> Run<()> {
        let payload = payload.widen(self.p.ports[key].argument.as_ref())?;
        match self.find(key) {
            Ok(i) => self.cut(i, dest, key, payload, boundaries),
            Err(RuntimeError::Unhandled(_)) => self.terminal(dest, key, payload, boundaries),
            Err(e) => Err(e),
        }
    }

    // RegisterCalls.terminal_miss. Only an unlabelled request which
    // exhausted the visible arms can reach the host. Returning through
    // a crossed callback closes exactly the edges opened by that call.
    fn terminal(&mut self, dest: u32, key: usize, payload: V, boundaries: usize) -> Run<()> {
        let links = &self.p.terminals;
        let action = links
            .actions
            .get(&key)
            .ok_or(RuntimeError::Unhandled(key))?;
        let value = self.invocation.as_mut().ok_or(Invalid)?.serve(
            action,
            links.sites.get(&self.pc),
            payload,
        )?;
        let value = self.unwind(value, boundaries)?;
        self.write(dest, value);
        Ok(())
    }

    fn detached(&self, i: usize, at: Origin, width: u32) -> usize {
        let height = at.base + width as usize;
        let younger = &self.marks[i + 1..];
        // The first return goes straight to Leave. No younger
        // delimiter or live cell may point into the saved prefix.
        if self
            .calls
            .get(at.calls)
            .is_some_and(|r| r.leaves(self.p, width))
            && younger.iter().all(|m| match m {
                Mark::Handler { at: inner, .. } | Mark::Join { at: inner, .. } => {
                    inner.base >= height && inner.calls > at.calls
                }
                Mark::State { position, .. } => *position >= height,
                _ => true,
            })
        {
            width as usize
        } else {
            0
        }
    }

    // Both paths test the same return, boundary, reply and width
    // requirements. In direct execution self.base is the start of all
    // unexpanded windows, so every installer operand is still in regs.
    fn can_transfer(&self, arm: &Arm, at: Origin, skip: usize, boundaries: usize) -> bool {
        skip != 0
            && boundaries == 0
            && self.p.ports[arm.operation].reply.is_none()
            && self.base >= at.base + skip
            && at.calls > 0
    }

    fn transfer_id(&self, arm: &Arm, at: Origin, skip: usize, boundaries: usize) -> Option<u32> {
        arm.transfer
            .filter(|_| self.can_transfer(arm, at, skip, boundaries))
    }

    pub(super) fn immediate_word(
        &mut self,
        key: usize,
        payload: direct::Word,
    ) -> Run<Option<direct::Word>> {
        use direct::Word;
        if !matches!(
            payload,
            Word::Unit | Word::Int(_) | Word::Bit(_) | Word::Float(_)
        ) {
            return Ok(None);
        }
        // The innermost installation is only a candidate here.
        // Reject a nontransferable arm without walking its boundaries
        // twice, once in this window and again after expansion.
        let Some(i) = self.nearest(key) else {
            return Ok(None);
        };
        let Mark::Handler {
            at, width, table, ..
        } = self.marks[i]
        else {
            return Err(Invalid);
        };
        let arm = self.p.handlers[table]
            .arms
            .iter()
            .find(|arm| arm.operation == key)
            .ok_or(Invalid)?;
        if !arm.keep || arm.transfer.is_none() {
            return Ok(None);
        }
        let Some(id) = self.transfer_id(arm, at, self.detached(i, at, width), 0) else {
            return Ok(None);
        };
        let t = &self.p.transfers[id as usize];
        if t.retained {
            return Ok(None);
        }
        let Ok(value) = payload.expand().widen(self.p.ports[key].argument.as_ref()) else {
            return Ok(None);
        };
        // GuardedLookup.checked. No refresh or reply before checking
        // that the usual search selects this very installation.
        if !self.unrestricted(key) && self.restricted(key, i) != Some(i) {
            return Ok(None);
        }
        // Immediate.response. Rejection leaves even the installation
        // identity unchanged. A committed reply advances past this send.
        self.transfer_value(t, i, &value, None, |answer| match answer {
            V::Unit => Some(Word::Unit),
            _ => Word::number(&answer),
        })
    }

    fn cut(&mut self, i: usize, dest: u32, key: usize, payload: V, boundaries: usize) -> Run<()> {
        let Mark::Handler {
            at,
            width,
            table,
            installation,
            loop_retries,
        } = self.marks[i]
        else {
            return Err(Invalid);
        };
        let arm = self.p.handlers[table]
            .arms
            .iter()
            .find(|a| a.operation == key)
            .ok_or(Invalid)?;
        if TRACE {
            self.report.chosen.push((key, table, installation))
        }
        let k = 'capture: {
            if !arm.keep {
                break 'capture V::Unit;
            }
            let height = at.base + width as usize;
            self.regs.truncate(self.base + dest as usize);
            let skip = self.detached(i, at, width);
            let plan = self
                .transfer_id(arm, at, skip, boundaries)
                .map(|t| &self.p.transfers[t as usize]);
            if let Some(t) = plan
                && !t.retained
                && self.transfer(t, i, dest, &payload, None)?
            {
                return Ok(());
            }
            let interrupted = if skip != 0 {
                self.interrupted(height)?
            } else {
                0
            };
            if !self.debugging
                && boundaries == 0
                && interrupted == 0
                && let Some(use_) = arm.shallow.as_deref()
            {
                match use_ {
                    linear::Shallow::Discard(w) if *w == width => break 'capture V::Unit,
                    linear::Shallow::Via(pass)
                        if self.forward_reply(i, skip, arm, pass, &payload)? =>
                    {
                        return Ok(());
                    }
                    linear::Shallow::Split(split) => {
                        if let Some(j) =
                            self.arm_test(at.base, arm.pc, split.at, width, split.test, &payload)
                        {
                            let (pc, reply) = &split.arms[j];
                            if let Some(reply) = reply {
                                if self.shallow_reply(i, skip, arm, (*pc, reply), &payload)? {
                                    return Ok(());
                                }
                            } else if self.marks.len() == i + 1
                                && loop_retries == 0
                                && matches!(self.p.code.get(*pc), Some(&Instr::Forward(w,t,k))
                                    if (w,t,k) == (width,table,key))
                                && let Some(outer) = self.scan(key, i)
                            {
                                // Forward would immediately reinstall this exact handler.
                                // Leave it in the outer packet, skipping only its offer.
                                // Only the top mark may take this path, so the nested
                                // cut cannot recurse again.
                                if TRACE {
                                    self.report.forwarded += 1;
                                }
                                return self.cut(outer, dest, key, payload, boundaries);
                            }
                        }
                    }
                    linear::Shallow::Once(reply)
                        if self.shallow_reply(i, skip, arm, (arm.pc, reply), &payload)? =>
                    {
                        return Ok(());
                    }
                    _ => (),
                }
            }
            let fork = plan.filter(|t| t.retained);
            let marks = self.marks[i + 1..]
                .iter()
                .map(|m| m.rebase(at, ZERO))
                .collect();
            let mut regs = SmallVec::with_capacity(self.regs.len() - at.base - skip);
            if fork.is_some() {
                // Preserve the live interval for the immediate reply.
                // The escaping reader gets the old markers and call costs.
                regs.extend(self.regs[height..].iter().cloned());
            } else {
                regs.extend(self.regs[at.base + skip..height].iter().cloned());
                regs.extend(self.regs.drain(height..));
            }
            if TRACE {
                self.report.captures += 1;
                self.report.saved_registers += regs.len();
                self.report.skipped_registers += skip;
            }
            let packet = Packet {
                source: (table, key),
                skip,
                interrupted,
                installation,
                pc: self.pc,
                base: self.base - at.base,
                cost: self.used - at.used,
                boundaries,
                regs,
                marks,
                calls: SmallVec::from_slice(&self.calls[at.calls..]),
            };
            let k = if let Some(mut storage) = self.spare.take() {
                *Rc::get_mut(&mut storage).ok_or(Invalid)? = packet;
                if TRACE {
                    self.report.recycled += 1;
                }
                V::Resume(storage)
            } else {
                V::Resume(Rc::new(packet))
            };
            if let Some(t) = fork
                && self.transfer(t, i, dest, &payload, Some(&k))?
            {
                return Ok(());
            }
            k
        };
        while self.marks.len() > i {
            self.pop().ok_or(Invalid)?;
        }
        self.restore(at, width);
        self.regs.push(payload);
        self.regs.push(k);
        self.pc = arm.pc;
        Ok(())
    }

    // A failed payload test forwards the original request. The skipped
    // handler must be captured by the next successful arm. It can handle
    // a later request when that arm resumes the computation.
    pub(super) fn forward(&mut self, width: u32, table: usize, key: usize) -> Run<()> {
        let payload = self.read(Src::Local(width))?;
        let V::Resume(mut k) = self.read(Src::Local(width + 1))? else {
            return Err(Invalid);
        };
        if k.cost > self.depth - self.used {
            return Err(RuntimeError::Depth);
        }
        if TRACE {
            self.report.forwarded += 1
        }
        let limit = self.marks.len();
        let at = self.origin();
        self.push(Mark::Handler {
            at,
            width,
            table,
            installation: k.installation,
            loop_retries: 0,
        });
        for &mark in &k.marks {
            self.push(mark.rebase(ZERO, at));
        }
        self.calls.extend_from_slice(&k.calls);
        self.regs.truncate(at.base + width as usize);
        let dest = u32::try_from(k.skip + k.regs.len() - k.base).map_err(|_| Invalid)?;
        let offset = width as usize - k.skip;
        // The failed arm no longer holds k. Transfer only the suffix,
        // keeping the live installer prefix and any other reader intact.
        if let Some(packet) = Rc::get_mut(&mut k) {
            self.regs.extend(packet.regs.drain(offset..));
        } else {
            self.regs.extend_from_slice(&k.regs[offset..]);
        }
        self.used += k.cost;
        self.pc = k.pc;
        self.base += k.base;
        match self.scan(key, limit) {
            Some(i) => self.cut(i, dest, key, payload, k.boundaries),
            None => self.terminal(dest, key, payload, k.boundaries),
        }
    }

    // All intervening marks must be owned by these calls. A state
    // cell, another handler, or a Join keeps its own lifetime.
    fn reentry(&self, k: &Packet, boundaries: usize) -> Option<(Origin, usize)> {
        let r = *self.calls.last()?;
        if k.skip == 0 || r.cost != 0 {
            return None;
        }
        let pending = r.boundaries + boundaries;
        let mut remaining = pending;
        for m in self.marks.iter().rev() {
            match *m {
                Mark::Activate(_, n) | Mark::Cross(_, n, _) => {
                    remaining = remaining.checked_sub(n)?
                }
                Mark::Handler { at, width, .. }
                    if remaining == 0
                        && k.skip == width as usize
                        && self.base == at.base + k.skip
                        && self.calls.len() == at.calls + 1
                        && r.leaves(self.p, width) =>
                {
                    return Some((at, pending));
                }
                _ => return None,
            }
        }
        None
    }

    pub(super) fn resume(
        &mut self,
        width: u32,
        k: Rc<Packet>,
        v: V,
        boundaries: usize,
        tail: bool,
    ) -> Run<()> {
        // In "catch (thunk ())", a thunk ending in "k v" would
        // introduce a Join, return and immediately Leave. Reuse that
        // delimiter when k has an equally wide, unread caller prefix.
        // Pending crossings unwind after the saved crossings.
        let mut carry = 0;
        let to = if tail && let Some((at, pending)) = self.reentry(&k, boundaries) {
            carry = pending;
            if TRACE {
                self.report.tail_resumes += 1
            }
            self.calls.pop();
            self.regs.truncate(self.base);
            self.base = at.base;
            at
        } else {
            self.regs.truncate(self.base + width as usize);
            self.push(Mark::Join {
                at: self.origin(),
                width,
                pc: self.pc,
                boundaries,
            });
            let to = Origin {
                base: self.regs.len(),
                ..self.origin()
            };
            self.regs.resize(to.base + k.skip, V::Unit);
            to
        };
        self.restore_packet(k, v, to, carry)
    }

    pub(super) fn restore_packet(
        &mut self,
        mut k: Rc<Packet>,
        v: V,
        to: Origin,
        carry: usize,
    ) -> Run<()> {
        if k.cost > self.depth - self.used {
            return Err(RuntimeError::Depth);
        }
        if TRACE {
            self.report.resumes += 1;
            self.report.restored_registers += k.regs.len();
        }
        for &mark in &k.marks {
            self.push(mark.rebase(ZERO, to));
        }
        self.calls.extend_from_slice(&k.calls);
        if carry != 0 {
            self.calls[to.calls].boundaries += carry;
        }
        self.used += k.cost;
        self.pc = k.pc;
        self.base = to.base + k.base;
        let reply = k.source.1;
        let boundaries = k.boundaries;
        // Release dead caller registers before testing uniqueness.
        // A pending second shot (even in a saved packet) still owns an
        // Rc, so only the final reader can drain this register window.
        if let Some(owned) = Rc::get_mut(&mut k) {
            if TRACE {
                self.report.consumed += 1;
            }
            self.regs.extend(owned.regs.drain(..));
            if self.spare.is_none()
                && owned.interrupted == 0
                && !owned.regs.spilled()
                && !owned.marks.spilled()
                && !owned.calls.spilled()
            {
                self.spare = Some(k);
            }
        } else {
            self.regs.extend_from_slice(&k.regs);
        }
        let v = v.widen(self.p.ports[reply].reply.as_ref())?;
        let value = self.unwind(v, boundaries)?;
        self.regs.push(value);
        Ok(())
    }

    pub(super) fn leave(&mut self, v: V) -> Run<()> {
        let (at, width, pc, boundaries, loop_retries) = match self.pop().ok_or(Invalid)? {
            Mark::Handler {
                at,
                width,
                table,
                loop_retries,
                ..
            } => (at, width, self.p.handlers[table].normal, 0, loop_retries),
            Mark::Join {
                at,
                width,
                pc,
                boundaries,
            } => (at, width, pc, boundaries, 0),
            _ => return Err(Invalid),
        };
        self.restore(at, width);
        self.pc = pc;
        let result = self.unwind(v, boundaries)?;
        self.regs.push(result);
        if loop_retries != 0 {
            self.resume_local(loop_retries - 1);
        }
        Ok(())
    }
}
