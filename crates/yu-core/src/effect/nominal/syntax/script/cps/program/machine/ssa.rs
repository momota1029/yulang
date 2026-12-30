//! Local continuations carry ordinary values and versions of state.
//! Only closed control graphs reach either evaluator. Rejection leaves
//! the original Step, handler chain and all live values intact.
use super::*;
use direct::Word;
use std::sync::{Arc, OnceLock};

mod cache;
mod columns;
use columns::Column;
mod traverse;
pub(in super::super) use cache::PlanCache;
use traverse::Site;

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
    Read(usize, Id),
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
    table: usize,
    key: usize,
    value: usize,
    count: usize,
}
#[derive(Default)]
struct Bindings {
    columns: SmallVec<[Column; 2]>,
    inputs: SmallVec<[i64; 8]>,
    state: SmallVec<[i64; 16]>,
}

#[derive(Default)]
struct Template {
    pc: usize,
    stop: Option<Answer>,
    plan: Plan,
    prepared: OnceLock<Option<portable::Prepared>>,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    heat: native::Heat,
    site: Option<Site>,
    depth: usize,
    bindings: Vec<(cache::Location, cache::Guard)>,
    // All positions are relative to the current frame. Every reference
    // must resolve to its recorded position, even when two alias.
    references: Vec<(u32, usize)>,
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
    pub(super) fn ssa_loop(
        &mut self,
        start: i64,
        len: usize,
        item: u32,
        exit: usize,
        column: Option<Src>,
    ) -> Run<()> {
        if !(64..=lanes::MAX_CELLS).contains(&len)
            || start.checked_add((len - 1) as i64).is_none()
            || self.regs.len() != self.base + item as usize
        {
            return Ok(());
        }
        let Some((body, mut args)) = self.ssa_plan(Site::Loop { item, exit, column }) else {
            return Ok(());
        };
        if !body.fits(self) {
            return Ok(());
        }
        let Some((outcome, native_from)) = body.evaluate(start, len, &mut args, self.report) else {
            self.report.ssa_rollbacks += 1;
            return Ok(());
        };
        let steps = match outcome {
            Outcome::Done => {
                if self.publish_loop(&body, &args, len, exit).is_none() {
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
        self.completed(&body, outcome, len, steps, native_from);
        Ok(())
    }

    fn completed(
        &mut self,
        _body: &Template,
        _outcome: Outcome,
        _len: usize,
        steps: usize,
        native_from: Option<usize>,
    ) {
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        if native_from.is_none() && _len < native::THRESHOLD {
            // Only count fully completed iterations after publication. A
            // cut never earns credit for the last, partial iteration.
            let completed = match _outcome {
                Outcome::Done => _len,
                Outcome::Stopped { iter, .. } => iter,
            };
            _body.heat.record(completed);
        }
        self.report.ssa_steps += steps;
        if let Some(prefix) = native_from {
            self.report.ssa_native_steps += steps - prefix;
        }
    }

    fn publish_loop(
        &mut self,
        body: &Template,
        args: &Bindings,
        len: usize,
        exit: usize,
    ) -> Option<()> {
        let installs = body.installs.checked_mul(len)?;
        if let Some(h) = body.handler {
            let sent = usize::try_from(args.state[h.count]).ok()?;
            self.ssa_commit(h.key, sent, installs, args.state[h.value])?;
            self.report.ssa_requests += sent;
        } else {
            self.serial = self.serial.checked_add(installs)?;
        }
        // Only infallible, disjoint cell writes follow handler publication.
        for &(offset, slot) in &body.cells {
            let kind = body.plan.nodes[body.plan.outputs[slot]].kind;
            self.regs[self.base + offset] = kind.unpack(args.state[slot]).expand();
        }
        self.pc = exit;
        Some(())
    }
}

impl Template {
    fn fits<const T: bool>(&self, m: &Machine<'_, T>) -> bool {
        m.depth.checked_sub(m.used).is_some_and(|d| d >= self.depth)
    }

    fn evaluate(
        &self,
        start: i64,
        len: usize,
        args: &mut Bindings,
        _report: &mut Report,
    ) -> Option<(Outcome, Option<usize>)> {
        // Bound total temporary storage to 32 KiB and preparation to
        // at most one element per four planned steps, across all inputs.
        let mut budget = (len / 4).min(4096);
        for column in &mut args.columns {
            column.prepare(&mut budget);
        }
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        if let Some(code) = native::Executable::lookup(&self.plan, args.inputs.len(), &args.columns)
        {
            // The prefix and threshold pay for compilation only. Even a
            // short run can use an already compiled full loop from item 0.
            _report.ssa_native_hits += 1;
            let outcome = code.run(start, len, &args.inputs, &mut args.state, &args.columns)?;
            return Some((outcome, Some(0)));
        } else if len >= native::THRESHOLD || self.heat.claim() {
            // A large upper bound need not mean a long run. At the first
            // native iteration, compilation should already cost less than
            // executing the prefix in the ordinary VM (see affine-handlers).
            // A short loop qualified through previous executions
            // and can be shorter than this prefix.
            let prefix = if len >= native::THRESHOLD && self.stop.is_some() {
                2_048
            } else {
                0
            };
            if prefix != 0 {
                let early = portable::run(
                    self,
                    start,
                    prefix,
                    &args.inputs,
                    &mut args.state,
                    &args.columns,
                )?;
                if matches!(early, Outcome::Stopped { .. }) {
                    return Some((early, None));
                }
            }
            let next = start + prefix as i64;
            let remaining = len - prefix;
            let (mut outcome, from) = match native::Executable::build(
                &self.plan,
                args.inputs.len(),
                _report,
                &args.columns,
            ) {
                Some(code) => (
                    code.run(
                        next,
                        remaining,
                        &args.inputs,
                        &mut args.state,
                        &args.columns,
                    )?,
                    Some(prefix),
                ),
                None => (
                    portable::run(
                        self,
                        next,
                        remaining,
                        &args.inputs,
                        &mut args.state,
                        &args.columns,
                    )?,
                    None,
                ),
            };
            if let Outcome::Stopped { iter, .. } = &mut outcome {
                *iter += prefix;
            }
            return Some((outcome, from));
        }
        Some((
            portable::run(
                self,
                start,
                len,
                &args.inputs,
                &mut args.state,
                &args.columns,
            )?,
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
