//! A continuation per register entry. The general graph passes arbitrary
//! values and the live effect context. Closed regions can privately
//! specialize their arguments and publish through the same exits.
use super::*;
use direct::Word;
use std::sync::{Arc, OnceLock};
use value::{Row, RowLayout};

mod application;
mod execute;
mod graph;
use graph::Exit;
pub(in super::super) use graph::Graph;
mod cache;
mod columns;
use columns::Column;
mod collect;
mod publish;
mod traverse;
pub(in super::super) use cache::PlanCache;
use publish::Finish;
use traverse::Site;

mod lower;
mod memory;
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

// One visit includes the exit test. Exhaustion abandons the entire
// private traversal, including already computed handler responses.
const INNER_VISITS: usize = 1024;

// Also bounds the portable evaluator's temporary label table.
const MAX_NODES: usize = 384;

// Definitions are numbered once. If/Else/End delimit two edges into
// a common continuation. Its parameters follow End, interleaved
// only with constants that are already available on both edges.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Constant(i64),
    Input(usize),
    State(usize),
    Index,
    Read(usize, Id),
    // These ordered operations consume the current memory on the
    // selected edge. Loads and lengths must never be commoned.
    Peek(usize, Id),
    Size(usize),
    Write(usize, Id, Id),
    Push(usize, Id),
    BreakIf(Id, usize),
    ToFloat(Id),
    Binary(Arithmetic, Id, Id),
    Divide(real::IntegerDivision, Id, Id),
    Not(Id),
    Require(Id),
    If(Id, usize),
    Else(usize),
    End,
    Phi(Id, Id, Id),
    // A closed tail call. The parameters immediately follow the header,
    // and all next arguments immediately precede the back edge.
    Header(usize),
    Parameter(Id),
    Repeat(Id, bool, Id),
    Argument(Id),
    Back(Id),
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
    memory: usize,
    nodes: Vec<Node>,
    outputs: Vec<Id>,
    // Values written to a private output row after a completed iteration.
    mapped: SmallVec<[Id; 2]>,
}
#[derive(Clone, Copy)]
struct HandlerState {
    table: usize,
    key: usize,
    value: Option<usize>,
    count: usize,
}
#[derive(Default)]
struct Bindings {
    memory: Vec<memory::Buffer>,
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
    arrays: Vec<memory::Array>,
    can_break: bool,
    handler: Option<HandlerState>,
    installs: usize,
    result: Option<usize>,
    // A product seed occupies the first slots, before any handler state.
    tuple_width: usize,
    // Machine code only stores the words. Reconstruction is specific
    // to the source program and never enters the native code cache.
    layout: Option<Arc<RowLayout>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Answer {
    Unit,
    Scalar(Kind),
}

enum Outcome {
    Done,
    Break {
        iter: usize,
        installs: usize,
    },
    Stopped {
        iter: usize,
        count: i64,
        value: i64,
        installs: usize,
    },
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn try_ssa_loop(
        &mut self,
        start: i64,
        len: usize,
        item: u32,
        exit: usize,
        column: Option<Src>,
    ) -> Option<Run<()>> {
        if !(64..=lanes::MAX_CELLS).contains(&len)
            || start.checked_add((len - 1) as i64).is_none()
            || self.regs.len() != self.base + item as usize
        {
            return None;
        }
        self.execute_ssa(
            Site::Loop { item, exit, column },
            start,
            len,
            0,
            Finish::Loop(exit),
        )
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
        if native_from.is_none() && (_len < native::THRESHOLD || _body.can_break) {
            // Only count fully completed iterations after publication. A
            // cut never earns credit for the last, partial iteration.
            let completed = match _outcome {
                Outcome::Done => _len,
                Outcome::Stopped { iter, .. } | Outcome::Break { iter, .. } => iter,
            };
            // A statically expanded loop visits one delimiter per inner
            // iteration. Bound the credit and never count an unvisited suffix.
            let weight = if _body.arrays.is_empty() {
                1
            } else {
                _body.installs.clamp(1, 16)
            };
            _body.heat.record(completed * weight);
        }
        self.report.ssa_steps += steps;
        if let Some(prefix) = native_from {
            self.report.ssa_native_steps += steps - prefix;
        }
    }
}

impl Template {
    fn evaluate(
        &self,
        start: i64,
        len: usize,
        args: &mut Bindings,
        mapped: &mut [i64],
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
            let outcome = code.run(start, len, args, mapped)?;
            return Some((outcome, Some(0)));
        } else if (!self.can_break && len >= native::THRESHOLD) || self.heat.claim() {
            // A large upper bound need not mean a long run. At the first
            // native iteration, compilation should already cost less than
            // executing the prefix in the ordinary VM (see affine-handlers).
            // A short loop qualified through previous executions
            // and can be shorter than this prefix.
            let prefix = if !self.can_break && len >= native::THRESHOLD && self.stop.is_some() {
                2_048
            } else {
                0
            };
            let (front, rest) = mapped.split_at_mut(prefix * self.plan.mapped.len());
            if prefix != 0 {
                let early = portable::run(self, start, prefix, args, front)?;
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
                Some(code) => (code.run(next, remaining, args, rest)?, Some(prefix)),
                None => (portable::run(self, next, remaining, args, rest)?, None),
            };
            if let Outcome::Stopped { iter, .. } = &mut outcome {
                *iter += prefix;
            }
            return Some((outcome, from));
        }
        // Only straight-line appends can bypass the common interpreter.
        // They never need the native prefix used for a possible stop.
        if let [a] = self.arrays.as_slice()
            && a.writes == 1
            && a.pushes == 1
            && !self.can_break
            && self.stop.is_none()
            && mapped.is_empty()
            && let Some(result) = portable::try_append(self, start, len, args)
        {
            return Some((result?, None));
        }
        Some((portable::run(self, start, len, args, mapped)?, None))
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
