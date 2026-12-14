//! ScriptContext.simulate. A raw return visits the pending computations
//! from innermost to outermost. Only the last return enters a value arm.
use super::*;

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
            && matches!(body.last(), Some(Step::Eval(last)) if last == from)
            && body
                .iter()
                .all(|s| matches!(s, Step::Eval(i) if (self.body_end..self.limit).contains(i)))
    }
}

#[derive(Clone, Default)]
pub(super) struct Pending(crate::effect::chain::Chain<(usize, Snapshot)>);

impl Runtime {
    // A further request should cut one descriptor even with many
    // consecutive reinstalls. Leave intervening delimiters in place.
    pub(super) fn restore_context(
        &mut self,
        owner: usize,
        pc: usize,
        snapshot: Snapshot,
        saved: &Saved<Frame>,
    ) {
        let (older, rest) = match saved.uncons() {
            Some((w, rest))
                if w.len() == 1
                    && w.first().owner == owner
                    && let Mode::Pending(p) = &w.first().mode =>
            {
                (p.clone(), rest)
            }
            _ => (Pending::default(), saved.clone()),
        };
        self.frames.delimiter(Frame {
            owner,
            mode: Mode::Pending(Pending(older.0.cons((pc, snapshot)))),
            back: None,
        });
        self.frames.restore(&rest);
    }
}

impl Pending {
    // Expansion is delayed until normal return. The checked blocks
    // have no dispatch point, so their return frames can share an array.
    pub(super) fn expand(self, owner: usize, h: &Code, frames: &mut Stack<Frame>) -> Option<Frame> {
        let mode = Mode::Shallow {
            detached: false,
            hidden: [].into(),
        };
        for (pc, arm) in self.0.iter() {
            frames.push(Frame {
                owner,
                mode: mode.clone(),
                back: Some(Return {
                    charged: false,
                    pc: *pc,
                    dest: h.value,
                    arm: Some(arm.clone()),
                    caller: None,
                }),
            });
        }
        frames.pop()
    }
}
