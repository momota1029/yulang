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
pub(super) use ssa::PlanCache;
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
    m.run(visit)?;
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

    fn run(&mut self, mut visit: impl FnMut(&Self) -> bool) -> Run<()> {
        use Instr::*;
        loop {
            if !visit(self) {
                return Ok(());
            }
            if TRACE {
                self.report.max_marks = self.report.max_marks.max(self.marks.len());
                self.report.max_registers = self.report.max_registers.max(self.regs.len());
                self.report.max_returns = self.report.max_returns.max(self.calls.len());
            }
            let op = self.p.code[self.pc];
            self.pc += 1;
            // Share one inlined register write across single-result instructions.
            // Operations that manage their own window or transfer control continue
            // directly, after completing any additional work on their registers.
            let (dst, value) = match op {
                Copy(dst, x) => (dst, self.read(x)?),
                Publish(i, x) => {
                    let mut v = self.read(x)?;
                    if let Some(Some(target)) = self.p.initial.get(i as usize) {
                        if matches!(v, V::Reference(_)) {
                            let pos = self.cell(x)?;
                            let initial = std::mem::replace(&mut self.regs[pos], V::Unit);
                            self.regs[pos] = initial.widen(Some(target))?;
                        } else {
                            v = v.widen(Some(target))?;
                        }
                    }
                    self.globals[i as usize] = Some(v);
                    continue;
                }
                Unless(test, to) => {
                    if !self.read_bit(test)? {
                        self.pc = to
                    }
                    continue;
                }
                Case(src, arm, miss) => {
                    self.case(src, &self.p.cases[arm as usize], miss)?;
                    continue;
                }
                ListCase(dst, src, test, miss) => {
                    self.list_case(dst, src, test, miss)?;
                    continue;
                }
                Jump(to) => {
                    self.pc = to;
                    continue;
                }
                Gather(dst, args) => {
                    let values = self.gather::<[V; 4]>(args)?;
                    self.regs.truncate(self.base + dst as usize);
                    self.regs.extend(values);
                    continue;
                }
                Recognize(dst, x, rule) => {
                    let text = self.read(x)?;
                    if let Some(captures) = self.p.rules[rule as usize].whole(text.text()?) {
                        self.write(dst, V::Bit(true));
                        self.regs.extend(captures.into_iter().map(V::capture));
                    } else {
                        self.write(dst, V::Bit(false))
                    }
                    continue;
                }
                Not(dst, x) => (dst, V::Bit(!self.read_bit(x)?)),
                Binary(dst, op, x, y) => {
                    if let Some(v) = self.scalar_binary(x, op, y) {
                        match v {
                            direct::Word::Int(n) => self.write(dst, V::Small(n)),
                            direct::Word::Bit(b) => {
                                // Keep the register on both edges. A short circuit
                                // can still use the predicate as its result.
                                self.write(dst, V::Bit(b));
                                if !self.debugging
                                    && let Some(&Unless(Src::Local(test), to)) =
                                        self.p.code.get(self.pc)
                                    && test == dst
                                {
                                    self.pc = if b { self.pc + 1 } else { to };
                                }
                            }
                            _ => self.write(dst, v.expand()),
                        }
                        continue;
                    }
                    let mut right = self.consume(y)?;
                    let mut left = self.consume(x)?;
                    if matches!(op, Arithmetic::Eq)
                        && let Some(id) = self.comparison(&mut left, &mut right)
                    {
                        let start = self.regs.len();
                        self.regs.extend([V::Unit, left, right]);
                        self.enter(
                            dst,
                            V::Function(id),
                            id,
                            start,
                            self.boundaries,
                            CallMode::default(),
                        )?;
                        continue;
                    }
                    if matches!(op, Arithmetic::Add) {
                        if left.is_list() && right.is_list() {
                            self.append_lists(dst, left, right)?;
                            continue;
                        }
                        if left.text().is_ok() && right.text().is_ok() {
                            self.append_text(dst, left, right)?;
                            continue;
                        }
                    }
                    (dst, value::binary(op, left, right)?)
                }
                Closure(dst, function, up) => {
                    if matches!(self.p.functions[function as usize].entry, Entry::Reply(_))
                        && let &[x] = up.slice(self.p)
                        && let V::Resume(k) = self.read(x)?
                    {
                        if TRACE {
                            self.report.delayed_resumes += 1;
                        }
                        self.write(dst, V::Suspended(function, k));
                        continue;
                    }
                    let owners = self.lexical_owners();
                    if up.count == 0 && owners.is_empty() {
                        self.write(dst, V::Function(function));
                        continue;
                    }
                    if TRACE {
                        self.report.closures += 1
                    }
                    let captures = self.gather(up)?;
                    (
                        dst,
                        V::Closure(
                            function,
                            Rc::new(value::Closure {
                                owners,
                                captures,
                                guard: None,
                            }),
                        ),
                    )
                }
                SelectWidths(dst, source, slots) => {
                    let mut callee = self.read(source)?;
                    callee.select_widths(self.p, self.gather(slots)?)?;
                    if TRACE {
                        self.report.closures += 1;
                    }
                    (dst, callee)
                }
                Sibling(dst, leader, id) => (dst, self.read(leader)?.sibling(id)?),
                Argument(dst, f, x, ready) => {
                    let callee = self.read(f)?;
                    let value = self.consume(x)?;
                    if !TRACE
                        && !self.debugging
                        && ready
                        && let Some((result, resume)) =
                            self.adjacent_application(dst, f, &callee, &value)
                    {
                        #[cfg(test)]
                        {
                            self.report.strict_calls += 1;
                        }
                        self.write(dst, result);
                        self.pc = resume;
                        continue;
                    }
                    let delayed = callee.delayed(self.p);
                    drop(callee);
                    match (delayed, ready) {
                        (true, true) => self.write(dst, V::Ready(Rc::new(value))),
                        (false, false) => {
                            self.call(dst, value, Args::default(), CallMode::default())?
                        }
                        _ => self.write(dst, value),
                    }
                    continue;
                }
                Primitive(dst, op, args, depth) => {
                    // A closed scalar activation counts every dependency,
                    // including otherwise free forwarding functions.
                    if depth != 0
                        && self.calls.last().is_some_and(|r| r.root == SCALAR)
                        && self.depth - self.used < depth as usize
                    {
                        return Err(RuntimeError::Depth);
                    }
                    if TRACE {
                        self.report.calls += 1;
                        self.report.primitives += 1;
                    }
                    if self.native_results(dst, op, args)? {
                        continue;
                    }
                    let result = self.primitive(op, args)?;
                    (dst, result)
                }
                Call {
                    dest,
                    function,
                    args,
                    tail,
                    edge,
                } => {
                    // A register can hold the same closed function as a
                    // literal call target. Closures and transported functions
                    // still enter via call.
                    let callee = self.consume(function)?;
                    if let V::Function(id) = callee
                        && edge == Edge::Ordinary
                        && let f = &self.p.functions[id as usize]
                        && f.arity == args.count as usize
                        && let Some(target) = self.strict_target(id, f, tail)
                        && self.used <= self.depth
                        && self.calls.last().is_none_or(|r| r.root != SCALAR)
                    {
                        if f.numeric && self.numeric(dest, id, &[], args, tail).is_some() {
                            if TRACE {
                                self.report.strict_calls += 1;
                            }
                            continue;
                        }
                        match *args.slice(self.p) {
                            [x] => {
                                let x = self.consume(x)?;
                                self.strict(dest, id, target, [x], tail)?;
                            }
                            [x, y] => {
                                let xs = [self.consume(x)?, self.consume(y)?];
                                self.strict(dest, id, target, xs, tail)?;
                            }
                            [x, y, z] => {
                                let xs = [self.consume(x)?, self.consume(y)?, self.consume(z)?];
                                self.strict(dest, id, target, xs, tail)?;
                            }
                            [x, y, z, w] => {
                                let xs = [
                                    self.consume(x)?,
                                    self.consume(y)?,
                                    self.consume(z)?,
                                    self.consume(w)?,
                                ];
                                self.strict(dest, id, target, xs, tail)?;
                            }
                            _ => unreachable!("strict arity"),
                        }
                        continue;
                    }
                    self.call(dest, callee, args, CallMode { tail, edge })?;
                    continue;
                }
                Return(x) => {
                    // This window ends now. Removing a local changes
                    // no caller slot, even for an aliased result.
                    let value = match x {
                        Src::Local(i) => self.regs.swap_remove(self.base + i as usize),
                        _ => self.read(x)?,
                    };
                    self.returned(value)?;
                    continue;
                }
                Enter(table, width) => {
                    self.install(table, width, 0);
                    continue;
                }
                Label(dst) => {
                    let Some(Mark::Handler { installation, .. }) = self.marks.last() else {
                        return Err(Invalid);
                    };
                    (dst, V::Label(*installation))
                }
                Addressed(dst, key, target, x) => {
                    let V::Label(label) = self.read(target)? else {
                        return Err(Invalid);
                    };
                    self.addressed(dst, key, label, self.read(x)?)?;
                    continue;
                }
                Leave(Src::Unit) if !TRACE && !self.debugging && self.advance_range().is_some() => {
                    continue;
                }
                Leave(x) => {
                    self.leave(self.read(x)?)?;
                    continue;
                }
                Forward(width, table, key) => {
                    self.forward(width, table, key)?;
                    continue;
                }
                Send(dst, key, x) => {
                    self.send(dst, key, self.read(x)?, 0)?;
                    continue;
                }
                Throw(dst, x) => {
                    let V::Variant(data, _) = self.read(x)? else {
                        return Err(Invalid);
                    };
                    let (tag, payload) = Rc::unwrap_or_clone(data);
                    self.send(
                        dst,
                        tag.error.ok_or(Invalid)?,
                        payload.unwrap_or(V::Unit),
                        0,
                    )?;
                    continue;
                }
                Write(x, newline) => {
                    self.read(x)?.show(&mut self.output)?;
                    if newline {
                        self.output.push('\n')
                    }
                    if let Some(host) = &mut self.invocation {
                        host.write(&self.output)?;
                        self.output.clear();
                    }
                    continue;
                }
                Format(dst, x, fmt) => {
                    let v = self
                        .read(x)?
                        .display(fmt.map(|i| &self.p.formats[i as usize]))?;
                    (dst, v)
                }
                Width(dst, id) => (dst, self.width(&self.p.widths[id as usize])?),
                Widen(dst, x, source, comparison) => {
                    let tag = match self.read(source)? {
                        V::Minimum(Base::Int) => None,
                        V::Minimum(b) => Some(b),
                        V::Width(_, tag) => tag,
                        _ => return Err(Invalid),
                    };
                    let value = self.read(x)?;
                    let widened = match (tag, &value) {
                        (Some(b), V::Small(_)) => value.widen(Some(&Shape::Number(b)))?,
                        (Some(b), V::Scalar(v)) if v.kind() != b && v.kind().below(b) => {
                            value.widen(Some(&Shape::Number(b)))?
                        }
                        (
                            Some(Base::Float),
                            V::List(..) | V::Variant(..) | V::Node(_) | V::WideNode(_),
                        ) if comparison => V::CompareReal(Rc::new(value)),
                        _ => value,
                    };
                    (dst, widened)
                }
                Cast(dst, x, ty) => {
                    let x = self
                        .consume(x)?
                        .widen(Some(&self.p.conversions[ty as usize]))?;
                    (dst, x)
                }
                Tag(dst, key, x) => {
                    let v = x.map(|src| self.read(src)).transpose()?;
                    self.tag_result(dst, key, results::Payload::Value(v))?;
                    continue;
                }
                Build(dst, shape) => {
                    let shape = &self.p.products[shape as usize];
                    if let Product::Tuple(args) = shape
                        && self.tuple_results(dst, *args)?
                    {
                        continue;
                    }
                    let v = self.build(dst, shape)?;
                    (dst, v)
                }
                Unpack(dst, x, n) => {
                    self.unpack(dst, x, n)?;
                    continue;
                }
                Project(dst, x, projection) => {
                    let key = &self.p.projections[projection as usize];
                    let v = if let Src::Local(i) = x {
                        self.regs[self.base + i as usize].project(key)?
                    } else {
                        self.read(x)?.project(key)?
                    };
                    (dst, v)
                }
                Index(dst, x, i) => {
                    if self.receives(self.pc, dst, 2)
                        && !TRACE
                        && !self.debugging
                        && let Some([a, b]) = self.indexed_pair(x, i)
                    {
                        self.write(dst, V::Small(a));
                        self.regs.push(V::Small(b));
                        self.pc += 1;
                        #[cfg(test)]
                        {
                            self.report.pair_reads += 1;
                        }
                        continue;
                    }
                    let value = match (x, i) {
                        (Src::Local(a), Src::Local(b)) => self.regs[self.base + a as usize].index(
                            &self.regs[self.base + b as usize],
                            &mut self.text_state.positions,
                        )?,
                        _ => self
                            .read(x)?
                            .index(&self.read(i)?, &mut self.text_state.positions)?,
                    };
                    (dst, value)
                }
                Range(dst, x, y, inclusive) => {
                    let range = self.read(x)?.range(&self.read(y)?, inclusive)?;
                    (dst, range)
                }
                OpenRange(dst, x, exclude) => {
                    let range = self.read(x)?.open_range(exclude)?;
                    (dst, range)
                }
                Replace(dst, x) => {
                    self.regs[self.base + dst as usize] = self.read(x)?;
                    continue;
                }
                Push(dst, x) => {
                    let v = self.read(x)?;
                    let (items, has) = self.regs[self.base + dst as usize]
                        .push_buffer()
                        .ok_or(Invalid)?;
                    has.add(&v, items.is_empty());
                    items.push_back(v);
                    continue;
                }
                Reduce(fun, acc) => {
                    self.traverse_numeric::<false>(fun, acc)?;
                    continue;
                }
                Map(fun, acc) => {
                    self.traverse_numeric::<true>(fun, acc)?;
                    continue;
                }
                Batch(id) => {
                    self.batch(&self.p.plans[id as usize])?;
                    continue;
                }
                Bounds => {
                    self.skip_silent_loop()?;
                    continue;
                }
                StepFields(position, fields, width, end) => {
                    self.step_fields(position, fields, width, end)?;
                    continue;
                }
                Step(dst, seq, i, end) => {
                    let V::Small(i) = self.read(i)? else {
                        return Err(Invalid);
                    };
                    let seq = self.read(seq)?;
                    let item = if !TRACE
                        && !self.debugging
                        && let Some(rows) = seq.pair_rows()
                    {
                        rows.get(i as usize).map(|row| self.pair_item(row))
                    } else {
                        seq.step(i as usize)?
                    };
                    if let Some(x) = item {
                        self.write(dst, x);
                    } else {
                        self.pc = end;
                    }
                    continue;
                }
                Open(dst, x) => {
                    self.serial += 1;
                    self.write(dst, self.read(x)?);
                    self.regs.push(V::Reference(self.serial));
                    self.push(Mark::State {
                        position: self.base + dst as usize,
                        identity: self.serial,
                    });
                    continue;
                }
                Close(n) => {
                    for _ in 0..n {
                        if !matches!(self.pop(), Some(Mark::State { .. })) {
                            return Err(Invalid);
                        }
                    }
                    continue;
                }
                Load(dst, r) => {
                    let i = self.cell(r)?;
                    // Index replaces the loaded list in the same slot.
                    // Its other operand survives the original write, so
                    // borrow both until the result has been computed.
                    if !TRACE
                        && !self.debugging
                        && let Some(&Index(out, Src::Local(xs), Src::Local(index))) =
                            self.p.code.get(self.pc)
                        && out == dst
                        && xs == dst
                        && index < dst
                        && let V::List(..) = self.regs[i]
                    {
                        let v = self.regs[i].index(
                            &self.regs[self.base + index as usize],
                            &mut self.text_state.positions,
                        )?;
                        self.pc += 1;
                        #[cfg(test)]
                        {
                            self.report.indexed_loads += 1;
                        }
                        (dst, v)
                    } else {
                        (dst, self.regs[i].clone())
                    }
                }
                Store(r, x, path) => {
                    self.store(r, x, path)?;
                    continue;
                }
                Patch(dst, old, x, path) => {
                    let patched = self.patch(self.read(old)?, self.read(x)?, path)?;
                    (dst, patched)
                }
                Missing => return Err(Invalid),
                End => return Ok(()),
            };
            self.write(dst, value);
        }
    }
}
