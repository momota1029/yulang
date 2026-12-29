//! ScriptContext.simulate. A raw return visits the pending computations
//! from innermost to outermost. Only the last return enters a value arm.
use super::*;

#[derive(Clone, Copy)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct After {
    pub end: usize,
    pub(super) raw_only: bool,
}

impl After {
    pub(crate) fn new(end: usize) -> Self {
        Self {
            end,
            raw_only: false,
        }
    }

    // valid_context has already checked the destination and jump.
    // A single expression that only reads the raw result needs no arm.
    pub(in crate::recursive::branch::vm) fn prepare(
        self,
        pc: usize,
        steps: &mut [Step],
        image: &crate::recursive::branch::Image,
    ) {
        let raw_only = matches!(&steps[pc + 1..self.end],
            [Step::Eval(i), Step::Set {to, ..}, Step::Jump(_)] if image.raw_only(*i, *to));
        if let Step::Handler(op) = &mut steps[pc]
            && let Op::Resume {
                after: Some(block), ..
            } = op.as_mut()
        {
            block.raw_only = raw_only;
        }
    }
}

impl Code {
    pub(super) fn valid_context(
        &self,
        owner: usize,
        steps: &[Step],
        pc: usize,
        end: usize,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let Some(value) = self.value else {
            return false;
        };
        let Some([body @ .., Step::Set { to, from }, Step::Jump(target)]) = steps.get(pc + 1..end)
        else {
            return false;
        };
        self.snapshot
            && self.initial.is_empty()
            && (self.first..self.body_end).contains(&value)
            && kind(value) == Kind::Scalar
            && end < self.after
            && owner < *target
            && *target < pc
            && matches!(steps.get(*target), Some(Step::Handler(op)) if matches!(op.as_ref(), Op::Yield(id) if *id == owner))
            && *to == value
            && match body.last() {
                Some(Step::Eval(last)) => last == from,
                Some(Step::EvalRange { end, .. }) => end.checked_sub(1) == Some(*from),
                _ => false,
            }
            && body.iter().all(|s| match s {
                Step::Eval(i) => (self.body_end..self.limit).contains(i),
                Step::EvalRange { start, end } => self.body_end <= *start && *end <= self.limit,
                _ => false,
            })
    }
}

#[derive(Clone)]
enum Work {
    Captured(usize, Snapshot),
    Repeat(usize, usize),
}

#[derive(Clone, Default)]
pub(super) struct Pending(crate::effect::chain::Chain<Work>);

impl Runtime<'_> {
    // A further request should cut one descriptor even with many
    // consecutive reinstalls. Leave intervening delimiters in place.
    pub(super) fn restore_context(
        &mut self,
        owner: usize,
        pc: usize,
        snapshot: Option<Snapshot>,
        saved: &Saved<Frame>,
    ) -> Option<()> {
        let (mut older, rest) = match saved.uncons() {
            Some((w, rest))
                if w.len() == 1
                    && w.first().owner == owner
                    && let Mode::Pending(p) = &w.first().mode =>
            {
                (p.clone(), rest)
            }
            _ => (Pending::default(), saved.clone()),
        };
        // Adjacent executions of the same closed block share a count.
        // Keep each arithmetic operation and its original order.
        let work = if let Some(arm) = snapshot {
            Work::Captured(pc, arm)
        } else if let Some((Work::Repeat(last, n), tail)) = older.0.uncons()
            && *last == pc
        {
            let count = n.checked_add(1)?;
            older.0 = tail;
            Work::Repeat(pc, count)
        } else {
            Work::Repeat(pc, 1)
        };
        self.frames.delimiter(Frame {
            owner,
            mode: Mode::Pending(Pending(older.0.cons(work))),
            back: None,
        });
        self.frames.restore(&rest);
        Some(())
    }
}

impl Pending {
    // Expansion is delayed until normal return. The checked blocks
    // have no dispatch point, so their return frames can share an array.
    pub(super) fn expand(self, owner: usize, h: &Code, frames: &mut Stack<Frame>) -> Option<Frame> {
        for work in self.0.iter() {
            let frame = match work {
                Work::Repeat(pc, count) => Frame {
                    owner,
                    mode: Mode::Repeat {
                        pc: *pc,
                        count: *count,
                    },
                    back: None,
                },
                Work::Captured(pc, arm) => Frame {
                    owner,
                    mode: Mode::Shallow {
                        detached: false,
                        hidden: [].into(),
                    },
                    back: Some(Return {
                        charged: false,
                        pc: *pc,
                        dest: h.value,
                        arm: Some(arm.clone()),
                        caller: None,
                    }),
                },
            };
            frames.push(frame);
        }
        frames.pop()
    }
}
