//! Fresh.ScriptQueue. Queues belong to handler arguments. A capture
//! contains the action window, never the pending siblings in that arm.
use super::*;

#[derive(Clone, Default)]
pub(in super::super) struct Queue {
    front: Chain,
    rear: Chain,
}

#[derive(Clone, Default)]
struct Chain(Option<Rc<Link>>);
struct Link(Rc<Capture>, Chain);

impl Drop for Chain {
    fn drop(&mut self) {
        // Releasing a long, unique suffix must not recurse on the native stack.
        while let Some(mut link) = self.0.take().and_then(Rc::into_inner) {
            self.0 = link.1.0.take();
        }
    }
}

impl Chain {
    fn push(&self, k: Rc<Capture>) -> Self {
        Self(Some(Rc::new(Link(k, self.clone()))))
    }
}

impl Queue {
    fn push(&self, k: Rc<Capture>) -> Self {
        Self {
            front: self.front.clone(),
            rear: self.rear.push(k),
        }
    }

    fn pop(&self) -> Option<(Rc<Capture>, Self)> {
        let mut rest = self.clone();
        if rest.front.0.is_none() {
            let mut next = rest.rear.0.take();
            while let Some(link) = next {
                rest.front = rest.front.push(link.0.clone());
                next = link.1.0.clone();
            }
        }
        let link = rest.front.0.take()?;
        rest.front = link.1.clone();
        Some((link.0.clone(), rest))
    }
}

#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum ListStep {
    Push {
        from: usize,
        owner: usize,
        operation: usize,
        to: usize,
    },
    Pop {
        from: usize,
        answer: usize,
        rest: usize,
        empty: usize,
    },
}

impl ListStep {
    pub(super) fn valid(
        &self,
        pc: usize,
        steps: &[Step],
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let present = |i| mask(i).is_some();
        match *self {
            Self::Push {
                from,
                owner,
                operation,
                to,
            } => {
                present(from)
                    && present(to)
                    && kind(from) == Kind::Queue(owner, operation)
                    && kind(to) == kind(from)
                    && table(steps, owner).is_some_and(|h| {
                        owner < pc
                            && pc < h.after
                            && h.snapshot
                            && h.clauses.iter().any(|c| c.operation == operation)
                    })
            }
            Self::Pop {
                from,
                answer,
                rest,
                empty,
            } => {
                let Kind::Queue(owner, op) = kind(from) else {
                    return false;
                };
                present(from)
                    && present(answer)
                    && present(rest)
                    && kind(rest) == kind(from)
                    && kind(answer) == Kind::Queued(owner, op)
                    && kind(empty) == Kind::Scalar
                    && mask(empty) == Some(Union::atom(crate::interval::Base::Bool))
                    && table(steps, owner).is_some_and(|h| owner < pc && pc < h.after)
            }
        }
    }

    pub(super) fn execute(
        &self,
        runtime: &Runtime,
        steps: &[Step],
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<()> {
        match *self {
            Self::Push {
                from,
                owner,
                operation,
                to,
            } => {
                let k = runtime.answer(owner)?;
                if k.request.operation(steps)?.operation != operation {
                    return None;
                }
                let Slot::Queue(q) = cells.get(from)? else {
                    return None;
                };
                put(Some(to), Some(Slot::Queue(q.push(k))), cells, choices)
            }
            Self::Pop {
                from,
                answer,
                rest,
                empty,
            } => {
                let Slot::Queue(q) = cells.get(from)? else {
                    return None;
                };
                let pair = q.pop();
                let is_empty = pair.is_none();
                if let Some((k, tail)) = pair {
                    put(Some(answer), Some(Slot::Answer(k)), cells, choices)?;
                    put(Some(rest), Some(Slot::Queue(tail)), cells, choices)?;
                }
                put(
                    Some(empty),
                    Some(Slot::scalar(super::super::Value::Bit(is_empty))),
                    cells,
                    choices,
                )
            }
        }
    }
}
