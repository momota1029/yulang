//! Checking for loops and integer intervals. The fuel is shared by
//! the outer body and all callees. A partial result never changes the
//! machine, including the next Step and its control handler.
use super::*;
use batch::Source;
use smallvec::smallvec;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn skip_silent_loop(&mut self) {
        if self.used > self.depth || self.calls.last().is_some_and(|r| r.root == SCALAR) {
            return;
        }
        let Instr::Step(item, seq, _, exit) = self.p.code[self.pc] else {
            return;
        };
        // Exit propagation can put a Leave in each branch of the
        // body. They all resume at the handler's normal successor,
        // just before the increment and back edge.
        let Instr::Enter(table, _) = self.p.code[self.pc + 1] else {
            return;
        };
        if self.p.handlers[table].normal.checked_add(2) != Some(exit) {
            return;
        }
        let Ok(sequence) = self.read(seq) else { return };
        let Some((source, len)) = Source::from(&sequence) else {
            return;
        };
        if let Source::Range(start) = source
            && let Some(span) = Span::new(start, len)
            && let Some(calls) = self.silent_interval(item, exit, span)
        {
            if TRACE {
                self.report.calls += calls * len;
                self.report.silent_steps += len;
            }
            self.pc = exit;
        } else if (256..=lanes::MAX_CELLS).contains(&len)
            && let Some(plan) = real::check_loop::<TRACE>(self.p, self.pc + 2, item, exit)
            && let Some(done) = self.lanes.get_or_insert_with(Default::default).traverse(
                &plan,
                &[direct::Word::Unit; real::SLOTS],
                &source,
                0,
                len,
                Some(direct::Word::Int(0)),
                None,
            )
        {
            if TRACE {
                self.report.grouped_steps += len;
                self.report.checked_steps += len;
                if done.native {
                    self.report.native_steps += len;
                }
                self.report.calls += done.calls;
                self.report.numeric_calls += done.calls;
                self.report.tails += done.tails;
            }
            self.pc = exit;
        }
    }

    fn silent_interval(&self, item: u32, exit: usize, span: Span) -> Option<usize> {
        let body = Frame {
            start: item,
            slots: smallvec![Fact::Number(span)],
            up: &[],
        };
        let mut analysis = Analysis::new(self);
        // Only placed before a Step whose next instruction enters the
        // handler of a for loop. A successful path has to reach Leave.
        let Fact::Silent = analysis.run(body, self.pc + 2, 0, exit)? else {
            return None;
        };
        Some(analysis.calls)
    }

    pub(super) fn translate_range<const MAP: bool>(
        &mut self,
        id: u32,
        up: &[V],
        seq: Src,
    ) -> Option<V> {
        let sequence = self.read(seq).ok()?;
        let (Source::Range(start), len) = Source::from(&sequence)? else {
            return None;
        };
        let input = Fact::Number(Span::new(start, len)?);
        let slots = if MAP {
            smallvec![input]
        } else {
            smallvec![Fact::Prefix, input]
        };
        let mut analysis = Analysis::new(self);
        let result = analysis.call(id, up, slots, 0)?;
        let Span(lo, hi) = match (MAP, result) {
            (true, Fact::Number(span)) | (false, Fact::Appended(span)) => span,
            _ => return None,
        };
        if lo.checked_add((len - 1) as i64)? != hi {
            return None;
        }
        if TRACE {
            self.report.calls += analysis.calls * len;
            self.report.range_elements += len;
        }
        Some(V::List(
            0,
            Rc::new(value::Sequence::Range {
                first: lo.into(),
                len,
            }),
        ))
    }
}

// Invariant on a nonempty consecutive input: a singleton is constant,
// every other span is exactly the input plus a constant. Preserve the
// invariant at every operation, including operations before a branch.
#[derive(Clone, Copy)]
struct Span(i64, i64);

impl Span {
    fn new(lo: i64, len: usize) -> Option<Self> {
        // A singleton has no distinction between a translation and
        // a constant. Keep it on the ordinary path like an empty input.
        if len < 2 || len > u32::MAX as usize {
            return None;
        }
        Some(Self(lo, lo.checked_add((len - 1) as i64)?))
    }

    fn less(self, b: Self) -> Option<bool> {
        if self.1 < b.0 {
            Some(true)
        } else if self.0 >= b.1 {
            Some(false)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy)]
enum Fact {
    Number(Span),
    Truth(bool),
    Prefix,
    One(Span),
    Appended(Span),
    Inert,
    Silent,
}

impl Fact {
    fn constant(x: i64) -> Self {
        Self::Number(Span(x, x))
    }

    fn of(v: &V) -> Option<Self> {
        match v {
            V::Small(x) => Some(Self::constant(*x)),
            V::Bit(b) => Some(Self::Truth(*b)),
            _ => None,
        }
    }

    fn combine(self, op: Arithmetic, rhs: Self) -> Option<Self> {
        use Arithmetic::*;
        if let (Self::Prefix, Add, Self::One(x)) = (self, op, rhs) {
            return Some(Self::Appended(x));
        }
        let (Self::Number(a), Self::Number(b)) = (self, rhs) else {
            return None;
        };
        Some(match op {
            Add if a.0 == a.1 || b.0 == b.1 => {
                Self::Number(Span(a.0.checked_add(b.0)?, a.1.checked_add(b.1)?))
            }
            Sub if b.0 == b.1 => Self::Number(Span(a.0.checked_sub(b.0)?, a.1.checked_sub(b.1)?)),
            Less => Self::Truth(a.less(b)?),
            Greater => Self::Truth(b.less(a)?),
            Eq if a.1 < b.0 || b.1 < a.0 => Self::Truth(false),
            Eq if a.0 == a.1 && b.0 == b.1 => Self::Truth(a.0 == b.0),
            _ => return None,
        })
    }
}

type Slots = SmallVec<[Fact; 8]>;

struct Frame<'a> {
    start: u32,
    slots: Slots,
    up: &'a [V],
}

struct Analysis<'a, 'p, const TRACE: bool> {
    vm: &'a Machine<'p, TRACE>,
    fuel: usize,
    calls: usize,
}

impl<'a, 'p, const TRACE: bool> Analysis<'a, 'p, TRACE> {
    fn new(vm: &'a Machine<'p, TRACE>) -> Self {
        Self {
            vm,
            fuel: 64,
            calls: 0,
        }
    }

    fn read(&self, frame: &Frame, src: Src) -> Option<Fact> {
        match src {
            Src::Local(i) | Src::Take(i) if i >= frame.start => {
                frame.slots.get((i - frame.start) as usize).copied()
            }
            // Registers below the for sequence are invariant. Do not
            // treat the loop's position as such a register.
            Src::Local(i) if i < frame.start.saturating_sub(2) => {
                Fact::of(&self.vm.read(src).ok()?)
            }
            Src::Up(_) if frame.start > 1 => Fact::of(&self.vm.read(src).ok()?),
            Src::Up(i) => Fact::of(frame.up.get(i as usize)?),
            Src::Const(i) => Fact::of(self.vm.constants.get(i as usize)?),
            Src::Small(i) => Some(Fact::constant(i.into())),
            Src::Bit(b) => Some(Fact::Truth(b)),
            Src::Unit => Some(Fact::Inert),
            _ => None,
        }
    }

    fn call(&mut self, id: u32, up: &[V], slots: Slots, depth: u8) -> Option<Fact> {
        let f = self.vm.p.functions.get(id as usize)?;
        if depth >= 8 || f.strict != Some(id) || f.next.is_some() || f.arity != slots.len() {
            return None;
        }
        self.calls += 1;
        self.run(
            Frame {
                start: 1,
                slots,
                up,
            },
            f.pc,
            depth + 1,
            self.vm.p.code.len(),
        )
    }

    fn run(&mut self, mut frame: Frame, mut pc: usize, depth: u8, end: usize) -> Option<Fact> {
        use Instr::*;
        while pc < end {
            self.fuel = self.fuel.checked_sub(1)?;
            let p = self.vm.p;
            let read = |src| self.read(&frame, src);
            let (dst, value) = match *p.code.get(pc)? {
                Leave(Src::Unit) if depth == 0 => return Some(Fact::Silent),
                Return(src) if depth > 0 => return read(src),
                Tag(d, _, None) => (d, Fact::Inert),
                Copy(d, src) => (d, read(src)?),
                Binary(d, op, a, b) => (d, read(a)?.combine(op, read(b)?)?),
                Not(d, src) => {
                    let Fact::Truth(t) = read(src)? else {
                        return None;
                    };
                    (d, Fact::Truth(!t))
                }
                Unless(src, target) if target > pc => {
                    let Fact::Truth(t) = read(src)? else {
                        return None;
                    };
                    pc = if t { pc + 1 } else { target };
                    continue;
                }
                Jump(target) if target > pc => {
                    pc = target;
                    continue;
                }
                Build(d, i) => {
                    let Product::List(xs) = &p.products[i as usize] else {
                        return None;
                    };
                    let &[(src, false)] = xs.as_slice() else {
                        return None;
                    };
                    let Fact::Number(x) = read(src)? else {
                        return None;
                    };
                    (d, Fact::One(x))
                }
                Call {
                    dest,
                    function: Src::Function(id),
                    args,
                    edge: Edge::Ordinary,
                    ..
                } if args.count <= 4 => {
                    let values = args
                        .slice(p)
                        .iter()
                        .copied()
                        .map(read)
                        .collect::<Option<_>>()?;
                    (dest, self.call(id, &[], values, depth)?)
                }
                _ => return None,
            };
            let slot = dst.checked_sub(frame.start)? as usize;
            if slot > frame.slots.len() {
                return None;
            }
            frame.slots.truncate(slot);
            frame.slots.push(value);
            pc += 1;
        }
        None
    }
}
