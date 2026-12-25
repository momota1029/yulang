//! §5.4. One iteration of Yulang.DispatchKernel.seek. The stack itself
//! remains in Runtime::dispatch so only a skipped window is suspended.
//! An owner is a code address. Crossing an invocation or a bare shot can
//! give that address a new meaning in the caller's activation.
use super::*;

/// A second shot starts from the original request. Reading its initial
/// mask never requires allocating a Vec or changing a shared snapshot.
#[derive(Clone)]
pub(super) enum Mask {
    Shared(Arc<[usize]>),
    Edited(Vec<usize>),
}

/// The ordinary Script VM starts at zero and keeps only the activation
/// mask. An auxiliary signed projection consumes the same control decisions
/// when a caller supplies a starting vector and the missing debit history.
/// There is no optional map, new field, or dynamic dispatch on the hot path.
pub(super) trait Projection {
    fn active(&self, _owner: usize, open: bool) -> bool {
        open
    }
    fn resuming(&mut self, _: usize, _: bool, _: &[Intervening], _: &[usize]) {}
    fn invoking(&mut self, _: usize, _: bool, _: &[usize]) {}
    fn impose(&mut self, _: usize, _: usize, _: &[(usize, usize)]) {}
    #[cfg(test)]
    fn observe(&self, _: &Intervening, _: &[usize], _: bool) {}
}

pub(super) struct Ordinary;
impl Projection for Ordinary {
    #[cfg(test)]
    fn observe(&self, frame: &Intervening, protected: &[usize], blocked: bool) {
        observations::frame(frame, protected, blocked);
    }
}

impl Runtime<'_> {
    // DispatchKernel.seek_absent. Check every active owner, even hidden
    // ones: crossing a caller may change visibility. A miss needs neither
    // a cut nor the register copies that would immediately be undone.
    pub(super) fn uncaught_write(&self, q: &Send, steps: &[Step]) -> bool {
        if q.host != Some(HostOp::Write) || !q.installations.is_empty() {
            return false;
        }
        // A requested dispatch trace includes the visited windows.
        #[cfg(test)]
        if observations::REPORT.with_borrow(Option::is_some) {
            return false;
        }
        self.frames.frames().all(|frame| {
            !matches!(frame.mode, Mode::Active(_))
                || table(steps, frame.owner)
                    .is_some_and(|code| code.clauses.iter().all(|arm| arm.operation != q.operation))
        })
    }
}

impl Request {
    pub(super) fn probe<'a>(
        &mut self,
        q: &Send,
        frame: &Frame,
        code: &'a Code,
        steps: &[Step],
        start: usize,
        rows: &mut impl Projection,
    ) -> Option<(usize, &'a Clause)> {
        let owner = frame.owner;
        match &frame.mode {
            Mode::Shallow { hidden, .. } => {
                if let Some(back) = &frame.back
                    && let Some(Step::Handler(op)) =
                        back.pc.checked_sub(1).and_then(|i| steps.get(i))
                {
                    match op.as_ref() {
                        Op::Resume { between, .. } => self.resuming(owner, between, rows),
                        Op::Invoke(call) => self.invoking(q.operation, owner, call, back, rows),
                        _ => (),
                    }
                }
                self.impose(q.operation, owner, hidden, rows);
                None
            }
            Mode::Reply(reply) => {
                if let Some(passage) = &reply.passage
                    && passage.hidden.iter().any(|&(op, _)| op == q.operation)
                {
                    self.protect(&[passage.at]);
                    self.impose(q.operation, owner, &passage.hidden, rows);
                    self.entrances.push(Rc::downgrade(&reply.resume));
                }
                None
            }
            Mode::Boundary(site, entrance) => {
                if let Some(Step::Handler(op)) = steps.get(*site)
                    && let Op::Resume {
                        between, hidden, ..
                    } = op.as_ref()
                {
                    // The restrictions of the call itself also cover the
                    // reply, which is evaluated at the same place.
                    if let Some(e) = entrance.as_ref().filter(|e| e.opens(&self.entrances)) {
                        self.entrances.pop();
                        self.resuming(owner, &e.passage.outside, rows);
                    } else {
                        self.resuming(owner, between, rows);
                    }
                    self.impose(q.operation, owner, hidden, rows);
                }
                None
            }
            Mode::Active(_) if rows.active(owner, !self.hidden.read().contains(&owner)) => {
                q.visible_clause(owner, &code.clauses, start)
            }
            _ => None,
        }
    }

    // A restriction imposed by the caller or resumer itself
    // has priority over a freshly visible installation.
    fn impose(
        &mut self,
        operation: usize,
        owner: usize,
        hidden: &[(usize, usize)],
        rows: &mut impl Projection,
    ) {
        rows.impose(owner, operation, hidden);
        for &(op, id) in hidden {
            if op == operation {
                self.hidden.insert(id);
            }
        }
    }

    fn resuming(&mut self, owner: usize, between: &[Intervening], rows: &mut impl Projection) {
        if between.is_empty() {
            return;
        }
        let denied = self.hidden.read().contains(&owner);
        rows.resuming(owner, denied, between, &self.protected);
        self.hidden
            .forget(|id| between.iter().any(|f| f.handler == id));
        if denied {
            for frame in between {
                let blocked = frame.blocks(&self.protected);
                #[cfg(test)]
                rows.observe(frame, &self.protected, blocked);
                if blocked {
                    self.hidden.insert(frame.handler);
                }
            }
        }
    }

    fn invoking(
        &mut self,
        operation: usize,
        owner: usize,
        call: &Call,
        back: &Return,
        rows: &mut impl Projection,
    ) {
        // Consume the installation even when this call site itself
        // has no intervening handlers. It can matter at an older site.
        let open = !self.hidden.read().contains(&owner)
            || back.caller.as_ref().is_some_and(|(_, saved)| {
                self.installations.iter_mut().any(|(id, value)| {
                    if *id != owner
                        || value
                            .as_ref()
                            .is_some_and(|v| !call.installed(&saved.main, v))
                    {
                        return false;
                    }
                    *value = None;
                    true
                })
            });
        rows.invoking(owner, open, &call.between);
        if open {
            if !call.between.is_empty() {
                self.hidden.forget(|id| call.between.contains(&id));
            }
        } else {
            for &id in &call.between {
                self.hidden.insert(id);
            }
        }
        // Shared code acquires the protections of this particular caller.
        if let Some((_, guards)) = call.protection.iter().find(|(op, _)| *op == operation) {
            if self.protected.is_empty() {
                self.protected = guards.clone();
            } else {
                self.protect(guards);
            }
        }
    }

    fn protect(&mut self, guards: &[usize]) {
        if guards.iter().any(|at| !self.protected.contains(at)) {
            self.protected = self
                .protected
                .iter()
                .chain(guards.iter().filter(|at| !self.protected.contains(at)))
                .copied()
                .collect();
        }
    }
}

impl Mask {
    pub(super) fn read(&self) -> &[usize] {
        match self {
            Self::Shared(xs) => xs,
            Self::Edited(xs) => xs,
        }
    }

    fn insert(&mut self, id: usize) {
        if self.read().contains(&id) {
            return;
        }
        match self {
            Self::Edited(xs) => xs.push(id),
            Self::Shared(xs) => {
                let mut ids = Vec::with_capacity(xs.len() + 1);
                ids.extend_from_slice(xs);
                ids.push(id);
                *self = Self::Edited(ids);
            }
        }
    }

    fn forget(&mut self, affected: impl Fn(usize) -> bool) {
        match self {
            Self::Shared(xs) => {
                if xs.iter().any(|&id| affected(id)) {
                    *self = Self::Edited(xs.iter().copied().filter(|&id| !affected(id)).collect());
                }
            }
            Self::Edited(xs) => xs.retain(|&id| !affected(id)),
        }
    }
}
