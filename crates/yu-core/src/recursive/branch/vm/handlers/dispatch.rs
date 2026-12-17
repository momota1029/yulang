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

impl Request {
    pub(super) fn probe<'a>(
        &mut self,
        q: &Send,
        frame: &Frame,
        code: &'a Code,
        steps: &[Step],
        start: usize,
    ) -> Option<(usize, &'a Clause)> {
        let owner = frame.owner;
        match &frame.mode {
            Mode::Shallow { hidden, .. } => {
                if let Some(back) = &frame.back
                    && let Some(Step::Handler(op)) =
                        back.pc.checked_sub(1).and_then(|i| steps.get(i))
                {
                    match op.as_ref() {
                        Op::Resume { between, .. } => self.resuming(owner, between),
                        Op::Invoke(call) => self.invoking(q.operation, owner, call, back),
                        _ => (),
                    }
                }
                // A restriction imposed by the caller or resumer itself
                // has priority over a freshly visible installation.
                for &(op, id) in hidden.iter() {
                    if op == q.operation {
                        self.hidden.insert(id);
                    }
                }
                None
            }
            Mode::Active(_) if !self.hidden.read().contains(&owner) => code
                .clauses
                .iter()
                .enumerate()
                .skip(start)
                .find(|(_, a)| a.operation == q.operation),
            _ => None,
        }
    }

    fn resuming(&mut self, owner: usize, between: &[Intervening]) {
        if between.is_empty() {
            return;
        }
        let denied = self.hidden.read().contains(&owner);
        self.hidden
            .forget(|id| between.iter().any(|f| f.handler == id));
        if denied {
            for frame in between {
                let blocked = frame.blocks(&self.protected);
                #[cfg(test)]
                observations::frame(frame, &self.protected, blocked);
                if blocked {
                    self.hidden.insert(frame.handler);
                }
            }
        }
    }

    fn invoking(&mut self, operation: usize, owner: usize, call: &Call, back: &Return) {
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
            } else if guards.iter().any(|at| !self.protected.contains(at)) {
                self.protected = self
                    .protected
                    .iter()
                    .chain(guards.iter().filter(|at| !self.protected.contains(at)))
                    .copied()
                    .collect();
            }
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
