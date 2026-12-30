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
    // A terminal arm ends before the join. Only previous requests
    // resumed, and only the visited delimiters have been installed.
    Stop {
        value: Id,
        count: Id,
        installs: usize,
    },
}
#[derive(Clone, Copy, PartialEq, Eq)]
struct Node {
    kind: Kind,
    op: Op,
}
#[derive(Default, Clone, PartialEq, Eq)]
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
    stop: Option<Answer>,
    plan: Plan,
    inputs: Vec<i64>,
    state: Vec<i64>,
    cells: Vec<(usize, usize)>,
    handler: Option<HandlerState>,
    installs: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Answer {
    Unit,
    Scalar(Kind),
}

enum Outcome {
    Done,
    Stopped {
        iter: usize,
        count: i64,
        value: i64,
        installs: usize,
    },
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn ssa_loop(&mut self, start: i64, len: usize, item: u32, exit: usize) -> Run<()> {
        if !(64..=lanes::MAX_CELLS).contains(&len)
            || start.checked_add((len - 1) as i64).is_none()
            || self.regs.len() != self.base + item as usize
        {
            return Ok(());
        }
        let Some(mut body) = lower::build(self, item, exit) else {
            return Ok(());
        };
        let Some((outcome, native_from)) = body.evaluate(start, len, self.report) else {
            self.report.ssa_rollbacks += 1;
            return Ok(());
        };
        let steps = match outcome {
            Outcome::Done => {
                if self.publish_loop(body, len, exit).is_none() {
                    return Ok(());
                }
                len
            }
            Outcome::Stopped {
                iter,
                count,
                value,
                installs,
            } => {
                let (Some(h), Some(kind), Ok(resumed)) =
                    (body.handler, body.stop, usize::try_from(count))
                else {
                    return Err(Invalid);
                };
                let Some(total) = iter
                    .checked_mul(body.installs)
                    .and_then(|n| n.checked_add(installs))
                else {
                    return Ok(());
                };
                let answer = match kind {
                    Answer::Unit => V::Unit,
                    Answer::Scalar(kind) => kind.unpack(value).expand(),
                };
                if !self.ssa_stop(h.key, resumed, total, answer)? {
                    return Ok(());
                }
                self.report.ssa_stops += 1;
                self.report.ssa_requests += resumed + 1;
                iter + 1
            }
        };
        self.report.ssa_steps += steps;
        if let Some(prefix) = native_from {
            self.report.ssa_native_steps += steps - prefix;
        }
        Ok(())
    }

    fn publish_loop(&mut self, body: Loop, len: usize, exit: usize) -> Option<()> {
        let installs = body.installs.checked_mul(len)?;
        if let Some(h) = body.handler {
            let sent = usize::try_from(body.state[h.count]).ok()?;
            self.ssa_commit(h.key, sent, installs, body.state[h.value])?;
            self.report.ssa_requests += sent;
        } else {
            self.serial = self.serial.checked_add(installs)?;
        }
        // Only infallible, disjoint cell writes follow handler publication.
        for (pos, slot) in body.cells {
            let kind = body.plan.nodes[body.plan.outputs[slot]].kind;
            self.regs[pos] = kind.unpack(body.state[slot]).expand();
        }
        self.pc = exit;
        Some(())
    }
}

impl Loop {
    fn evaluate(
        &mut self,
        start: i64,
        len: usize,
        _report: &mut Report,
    ) -> Option<(Outcome, Option<usize>)> {
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        if let Some(code) = native::Executable::lookup(&self.plan, self.inputs.len()) {
            // The prefix and threshold pay for compilation only. Even a
            // short run can use an already compiled full loop from item 0.
            _report.ssa_native_hits += 1;
            let outcome = code.run(start, len, &self.inputs, &mut self.state)?;
            return Some((outcome, Some(0)));
        } else if len >= 32_768 {
            // A large upper bound need not mean a long run. At the first
            // native iteration, compilation should already cost less than
            // executing the prefix in the ordinary VM (see affine-handlers).
            let prefix = if self.stop.is_some() { 2_048 } else { 0 };
            if prefix != 0 {
                let early =
                    portable::run(&self.plan, start, prefix, &self.inputs, &mut self.state)?;
                if matches!(early, Outcome::Stopped { .. }) {
                    return Some((early, None));
                }
            }
            let next = start + prefix as i64;
            let remaining = len - prefix;
            let (mut outcome, from) =
                match native::Executable::build(&self.plan, self.inputs.len(), _report) {
                    Some(code) => (
                        code.run(next, remaining, &self.inputs, &mut self.state)?,
                        Some(prefix),
                    ),
                    None => (
                        portable::run(&self.plan, next, remaining, &self.inputs, &mut self.state)?,
                        None,
                    ),
                };
            if let Outcome::Stopped { iter, .. } = &mut outcome {
                *iter += prefix;
            }
            return Some((outcome, from));
        }
        Some((
            portable::run(&self.plan, start, len, &self.inputs, &mut self.state)?,
            None,
        ))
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
