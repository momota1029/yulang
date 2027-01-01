//! Calls grow an ordinary return stack. Only catch, resumption and the
//! dynamic boundaries of higher-order calls occur on the evidence stack.
use super::super::visibility::{Crossing, Visibility};
use super::*;
use crate::recursive::branch::primitive;
use smallvec::SmallVec;
use std::rc::Rc;
use value::{Partial, Transport, V};

mod batch;
mod bounds;
mod calls;
mod comparison;
mod debug;
pub use debug::{DebugFrame, DebugStop, DebugValue};
mod direct;
mod evidence;
mod lanes;
pub(super) use lanes::RangeCache;
mod lines;
mod lists;
mod numbers;
mod numeric;
mod ordered;
mod products;
mod rebuild;
pub(super) use rebuild::Plan as RebuildPlan;
mod reduce;
mod reply;
mod results;
mod ssa;
pub(super) use ssa::{Graph, PlanCache};
mod state;
mod transfer;
mod walk;
pub(super) use walk::WalkCache;

#[derive(Clone, Copy)]
struct Return {
    pc: usize,
    width: u32,
    // The first open entry of the current recursive group survives
    // tail transfers and is copied with any suspended return.
    root: u32,
    cost: usize,
    boundaries: usize,
    // Lexical parameters of this callee, independent of tail-call history.
    local: (usize, usize),
}

// These coordinates are relative to the cut while inside a packet.
#[derive(Clone, Copy)]
struct Origin {
    base: usize,
    calls: usize,
    used: usize,
}

#[derive(Clone, Copy)]
enum Mark {
    Handler {
        at: Origin,
        width: u32,
        table: usize,
        installation: usize,
        // Copied with the pending iteration in each continuation packet.
        loop_retries: u8,
    },
    Join {
        at: Origin,
        width: u32,
        pc: usize,
        boundaries: usize,
    },
    State {
        position: usize,
        identity: usize,
    },
    // Count logical edges even when adjacent identifiers share a mark.
    Activate(usize, usize),
    Cross(Transport, usize, usize),
}

pub(super) struct Packet {
    pub(super) source: (usize, usize),
    skip: usize,
    interrupted: usize,
    installation: usize,
    pc: usize,
    base: usize,
    cost: usize,
    boundaries: usize,
    // Most short suspensions fit in the packet's own allocation.
    // Larger intervals spill without bounding the semantic depth.
    regs: SmallVec<[V; 6]>,
    calls: SmallVec<[Return; 2]>,
    marks: SmallVec<[Mark; 4]>,
}

struct Machine<'a, const TRACE: bool> {
    debugging: bool,
    invocation: Option<&'a mut dyn terminal::Provider>,
    p: &'a Program,
    report: &'a mut Report,
    globals: Vec<Option<V>>,
    constants: Vec<V>,
    output: String,
    pc: usize,
    regs: Vec<V>,
    spare: Option<Rc<Packet>>,
    pair: Option<Rc<value::Components>>,
    words: Vec<direct::Word>,
    numeric_stack: numeric::Stack,
    local_loops: lanes::LocalCache,
    lanes: Option<Box<lanes::Engine>>,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    projections: walk::Projections,
    text_state: primitive::TextState,
    base: usize,
    calls: Vec<Return>,
    used: usize,
    depth: usize,
    marks: Vec<Mark>,
    // Columns contain ranks among active handlers. Intervening
    // joins, state and protections only affect their positions.
    positions: SmallVec<[usize; 8]>,
    columns: Vec<Vec<usize>>,
    crossings: usize,
    allowed: Vec<usize>,
    serial: usize,
    activation: usize,
    boundaries: usize,
}

pub(super) fn execute<'a, const TRACE: bool>(
    p: &'a Program,
    depth: usize,
    report: &'a mut Report,
    invocation: Option<&'a mut dyn terminal::Provider>,
) -> Run<Vec<u8>> {
    execute_with::<TRACE>(p, depth, report, invocation, false, |_| true)
}

fn execute_with<'a, const TRACE: bool>(
    p: &'a Program,
    depth: usize,
    report: &'a mut Report,
    invocation: Option<&'a mut dyn terminal::Provider>,
    debugging: bool,
    visit: impl FnMut(&Machine<'a, TRACE>) -> bool,
) -> Run<Vec<u8>> {
    if depth == 0 {
        return Err(RuntimeError::Depth);
    }
    let mut m = Machine::<TRACE> {
        debugging,
        p,
        report,
        globals: vec![None; p.globals],
        constants: p.constants.iter().cloned().map(V::pack).collect(),
        output: String::new(),
        invocation,
        pc: 0,
        // A small call with an active handler already spans several
        // frames. Skip the first two growths without scaling this hint
        // with program size or reserving for tiny straight-line programs.
        regs: Vec::with_capacity(if p.code.len() >= 16 { 16 } else { 0 }),
        spare: None,
        pair: None,
        words: Vec::new(),
        numeric_stack: numeric::Stack::default(),
        local_loops: lanes::LocalCache::default(),
        lanes: None,
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        projections: Default::default(),
        text_state: primitive::TextState::default(),
        base: 0,
        calls: Vec::new(),
        used: 1,
        depth,
        marks: Vec::new(),
        positions: SmallVec::new(),
        columns: vec![Vec::new(); p.parents.len()],
        crossings: 0,
        allowed: vec![0; p.family_count],
        serial: 0,
        activation: 0,
        boundaries: 0,
    };
    m.execute_graph(visit)?;
    Ok(m.output.into_bytes())
}

impl<'a, const TRACE: bool> Machine<'a, TRACE> {
    #[inline(always)]
    fn read(&self, src: Src) -> Run<V> {
        self.read_at(self.base, src)
    }

    // Keep local reads and integer literals in the dispatch loop.
    // Share the remaining operand switch across all instructions.
    #[inline(always)]
    fn read_at(&self, base: usize, src: Src) -> Run<V> {
        match src {
            Src::Local(i) | Src::Take(i) | Src::Shot(i) => Ok(self.regs[base + i as usize].clone()),
            Src::Small(i) => Ok(V::Small(i.into())),
            _ => self.read_other(base, src),
        }
    }

    #[inline(never)]
    fn read_other(&self, base: usize, src: Src) -> Run<V> {
        Ok(match src {
            Src::Local(_) | Src::Take(_) | Src::Shot(_) | Src::Small(_) => unreachable!(),
            Src::Up(i) | Src::CapturedShot(i) => {
                let V::Closure(_, f) = &self.regs[base] else {
                    return Err(Invalid);
                };
                f.captures[i as usize].clone()
            }
            Src::Peer(id) => self.regs[base].sibling(id)?,
            Src::Global(i) => self.globals[i as usize].as_ref().ok_or(Invalid)?.clone(),
            Src::Const(i) => self.constants[i as usize].clone(),
            Src::Function(id) => V::Function(id),
            Src::Operation(key) => V::Operation(key),
            Src::Constructor(key) => V::Constructor(key),
            Src::Minimum(b) => V::Minimum(b),
            Src::Bit(b) => V::Bit(b),
            Src::Unit => V::Unit,
        })
    }

    #[inline(always)]
    fn read_bit(&self, src: Src) -> Run<bool> {
        match src {
            Src::Local(i) | Src::Take(i) => match self.regs[self.base + i as usize] {
                V::Bit(b) => Ok(b),
                _ => Err(Invalid),
            },
            Src::Bit(b) => Ok(b),
            _ => self.read(src)?.bit(),
        }
    }

    fn consume(&mut self, x: Src) -> Run<V> {
        if let Src::Take(i) = x {
            Ok(std::mem::replace(
                &mut self.regs[self.base + i as usize],
                V::Unit,
            ))
        } else {
            self.read(x)
        }
    }

    #[inline(always)]
    fn write(&mut self, dst: u32, value: V) {
        let end = self.base + dst as usize;
        debug_assert!(end <= self.regs.len());
        self.regs.truncate(end);
        self.regs.push(value);
    }

    fn origin(&self) -> Origin {
        Origin {
            base: self.base,
            calls: self.calls.len(),
            used: self.used,
        }
    }

    fn restore(&mut self, at: Origin, width: u32) {
        self.base = at.base;
        self.regs.truncate(at.base + width as usize);
        self.calls.truncate(at.calls);
        self.used = at.used;
    }

    fn pop_return(&mut self) -> Run<Return> {
        let frame = self.calls.pop().ok_or(Invalid)?;
        self.regs.truncate(self.base);
        self.base -= frame.width as usize;
        self.used -= frame.cost;
        self.pc = frame.pc;
        Ok(frame)
    }

    #[inline]
    fn returned(&mut self, mut v: V) -> Run<()> {
        let frame = self.pop_return()?;
        if frame.boundaries != 0 {
            v = self.unwind(v, frame.boundaries)?;
        }
        self.regs.push(v);
        Ok(())
    }

    fn count_append(&mut self, left: &V, right: &V) -> Run<()> {
        if TRACE
            && let V::List(_, items) = left
            && left.len()? > 0
            && right.len()? > 0
        {
            // copied_items measures the left input. When the right
            // deque grows, its storage survives and the prefix moves.
            let prepend = left.len()? < right.len()?
                && matches!(right, V::List(_, xs)
                    if Rc::strong_count(xs) == 1 && Rc::weak_count(xs) == 0
                        && matches!(&**xs, value::Sequence::Flat(..)));
            let append = !prepend
                && Rc::strong_count(items) == 1
                && Rc::weak_count(items) == 0
                && matches!(
                    &**items,
                    value::Sequence::Flat(..) | value::Sequence::One(..)
                );
            self.report.reused_lists += usize::from(prepend || append);
            if !append {
                self.report.copied_items += left.len()?;
            }
        }
        Ok(())
    }
}
