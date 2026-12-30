//! Local continuations carry ordinary values and versions of state.
//! Only closed control graphs reach either evaluator. Rejection leaves
//! the original Step, handler chain and all live values intact.
use super::*;
use direct::Word;

mod lower;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
mod native;
mod portable;

type Id = usize;
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Int,
    Bit,
    Real,
}

// Definitions are numbered once. If/Else/End delimit two edges into
// a common continuation. Its parameters immediately follow End.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Constant(i64),
    Input(usize),
    State(usize),
    Index,
    Binary(Arithmetic, Id, Id),
    Divide(real::IntegerDivision, Id, Id),
    Not(Id),
    If(Id, usize),
    Else(usize),
    End,
    Phi(Id, Id, Id),
}
#[derive(Clone, Copy)]
struct Node {
    kind: Kind,
    op: Op,
}
#[derive(Default)]
struct Plan {
    nodes: Vec<Node>,
    outputs: Vec<Id>,
}
#[derive(Clone, Copy)]
struct HandlerState {
    key: usize,
    value: usize,
    count: usize,
}
#[derive(Default)]
struct Loop {
    plan: Plan,
    inputs: Vec<i64>,
    state: Vec<i64>,
    cells: Vec<(usize, usize)>,
    handler: Option<HandlerState>,
    installs: usize,
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn ssa_loop(&mut self, start: i64, len: usize, item: u32, exit: usize) {
        if !(64..=lanes::MAX_CELLS).contains(&len)
            || start.checked_add((len - 1) as i64).is_none()
            || self.regs.len() != self.base + item as usize
        {
            return;
        }
        let Some(mut body) = lower::build(self, item, exit) else {
            return;
        };
        let Some(installs) = body.installs.checked_mul(len) else {
            return;
        };
        let Some(native) = body.evaluate(start, len) else {
            self.report.ssa_rollbacks += 1;
            return;
        };
        // Only infallible, disjoint cell writes follow handler publication.
        if let Some(h) = body.handler {
            let Ok(sent) = usize::try_from(body.state[h.count]) else {
                return;
            };
            if self
                .ssa_commit(h.key, sent, installs, body.state[h.value])
                .is_none()
            {
                return;
            }
            self.report.ssa_requests += sent;
        } else if let Some(next) = self.serial.checked_add(installs) {
            self.serial = next;
        } else {
            return;
        }
        for (pos, slot) in body.cells {
            let kind = body.plan.nodes[body.plan.outputs[slot]].kind;
            self.regs[pos] = kind.unpack(body.state[slot]).expand();
        }
        self.pc = exit;
        self.report.ssa_steps += len;
        if native {
            self.report.ssa_native_steps += len;
        }
    }
}

impl Loop {
    fn evaluate(&mut self, start: i64, len: usize) -> Option<bool> {
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        if len >= 32_768
            && let Some(success) =
                native::run(&self.plan, start, len, &self.inputs, &mut self.state)
        {
            return success.then_some(true);
        }
        portable::run(&self.plan, start, len, &self.inputs, &mut self.state)?;
        Some(false)
    }
}

impl Kind {
    fn pack(v: Word) -> Option<(Self, i64)> {
        match v {
            Word::Int(i) => Some((Self::Int, i)),
            Word::Bit(b) => Some((Self::Bit, i64::from(b))),
            Word::Float(bits) => Some((Self::Real, bits as i64)),
            _ => None,
        }
    }
    fn unpack(self, bits: i64) -> Word {
        match self {
            Self::Int => Word::Int(bits),
            Self::Bit => Word::Bit(bits != 0),
            Self::Real => Word::Float(bits as u64),
        }
    }
}
