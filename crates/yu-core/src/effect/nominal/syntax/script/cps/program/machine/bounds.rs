//! Checked loops, integer intervals and finite row products. The outer
//! body and all callees share one fuel budget. A partial result never
//! changes the machine, including the next Step and its control handler.
use super::*;
use batch::Source;
use smallvec::smallvec;
mod rows;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn skip_silent_loop(&mut self) -> Run<()> {
        if self.used > self.depth || self.calls.last().is_some_and(|r| r.root == SCALAR) {
            return Ok(());
        }
        let Instr::Step(item, seq, Src::Local(position), exit) = self.p.code[self.pc] else {
            return Ok(());
        };
        // Exit propagation can put a Leave in each branch of the
        // body. They all resume at the handler's normal successor,
        // just before the increment and back edge.
        let Instr::Enter(table, _) = self.p.code[self.pc + 1] else {
            // A destructuring for-loop expands its item before installing
            // the loop handler. Only the SSA path models that extra step.
            if !TRACE
                && !self.debugging
                && matches!(self.p.code[self.pc + 1], Instr::Unpack(_, Src::Local(x) | Src::Take(x), 2) if x == item)
                && position.checked_add(1) == Some(item)
                && matches!(
                    self.regs.get(self.base + position as usize),
                    Some(V::Small(0))
                )
                && let Ok(rows) = self.read(seq)
                && (rows.pair_rows().is_some() || rows.product_words().is_some())
            {
                return self.ssa_loop(0, rows.len()?, item, exit, Some(seq));
            }
            return Ok(());
        };
        if self.p.handlers[table].normal.checked_add(2) != Some(exit) {
            return Ok(());
        }
        let Ok(sequence) = self.read(seq) else {
            return Ok(());
        };
        if let Some((source, len)) = Source::from(&sequence) {
            if !TRACE
                && position.checked_add(1) == Some(item)
                && self
                    .sent_column(&source, len, item, position, exit)
                    .is_some()
            {
                return Ok(());
            }
            if let Source::Range(start) = source
                && let Some(span) = Span::new(start, len)
            {
                if let Some(calls) = self.silent_interval(item, exit, span) {
                    if TRACE {
                        self.report.calls += calls * len;
                        self.report.silent_steps += len;
                    }
                    self.pc = exit;
                    return Ok(());
                }
                #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                if position.checked_add(1) == Some(item)
                    && self.reduce_calls(item, exit, start, len)
                {
                    return Ok(());
                }
            }
            // Long columns can already have a certified bound from
            // their producer. Let checked_loop consume it without a scan.
            const GROUP: usize = 256;
            if (8..GROUP).contains(&len)
                && position.checked_add(1) == Some(item)
                && matches!(self.regs[self.base + position as usize], V::Small(0))
                && matches!(source.word(0), Some(direct::Word::Float(_)))
                && self.silent_reals(item, exit, &source, len).is_some()
            {
                self.pc = exit;
                return Ok(());
            }
            if (GROUP..=lanes::MAX_CELLS).contains(&len) && position.checked_add(1) == Some(item) {
                let _ = self.checked_loop(&source, len, item, position, exit);
                if self.pc == exit {
                    return Ok(());
                }
            }
        }
        let original = self.pc;
        if let V::Range(ref span) = sequence
            && position.checked_add(1) == Some(item)
        {
            self.local_range(span, position, item, exit);
            // A partially executed loop always resumes on the original tape.
            if !TRACE
                && !self.debugging
                && self.pc == original
                && matches!(
                    self.regs.get(self.base + position as usize),
                    Some(V::Small(0))
                )
                && let Some((Source::Range(start), len)) = Source::from(&sequence)
            {
                return self.ssa_loop(start, len, item, exit, None);
            }
        } else if !TRACE
            && !self.debugging
            && matches!(sequence, V::List(..))
            && position.checked_add(1) == Some(item)
            && matches!(
                self.regs.get(self.base + position as usize),
                Some(V::Small(0))
            )
            && let Ok(len) = sequence.len()
        {
            return self.ssa_loop(0, len, item, exit, Some(seq));
        }
        Ok(())
    }

    // Check a silent path once under the hypothesis that the element
    // is finite, then discharge that hypothesis on the visible slice.
    fn silent_reals(&mut self, item: u32, exit: usize, source: &Source, len: usize) -> Option<()> {
        let body = Frame {
            start: item,
            slots: smallvec![Fact::Finite],
            up: Up::Values(&[]),
        };
        let mut analysis = Analysis::new(self);
        let Fact::Silent = analysis.run(body, self.pc + 2, 0, exit)? else {
            return None;
        };
        let finite = match source {
            Source::Reals(xs) => xs
                .iter()
                .all(|&bits| f64::from_bits(bits as u64).is_finite()),
            Source::Flat(xs, start) => xs
                .range(*start..*start + len)
                .all(|v| matches!(v, V::Float(bits) if f64::from_bits(*bits).is_finite())),
            _ => false,
        };
        if !finite {
            return None;
        }
        if TRACE {
            let (calls, tails) = (analysis.calls, analysis.tails);
            self.report.calls += calls * len;
            self.report.tails += tails * len;
            self.report.checked_steps += len;
            self.report.grouped_steps += len;
        }
        Some(())
    }

    fn silent_interval(&self, item: u32, exit: usize, span: Span) -> Option<usize> {
        let body = Frame {
            start: item,
            slots: smallvec![Fact::Number(span)],
            up: Up::Values(&[]),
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
        let result = match (MAP, analysis.call(id, Up::Values(up), slots, 0)?) {
            (true, item) => item,
            (false, Fact::Appended(span)) => Fact::Number(span),
            _ => return None,
        };
        let (base, word) = match result {
            Fact::Number(Span(lo, hi)) if lo == hi => (Base::Int, lo),
            Fact::Truth(b) => (Base::Bool, i64::from(b)),
            Fact::Real(bits) => (Base::Float, bits as i64),
            Fact::Number(Span(lo, hi)) if lo.checked_add((len - 1) as i64)? == hi => {
                if TRACE {
                    self.report.calls += analysis.calls * len;
                    self.report.range_elements += len;
                }
                return Some(V::List(
                    0,
                    Rc::new(value::Sequence::Range {
                        first: lo.into(),
                        len,
                    }),
                ));
            }
            _ => return None,
        };
        // Only the result is repeated. The analysis has already checked
        // every instruction, including unused work, over the entire input.
        if len > lanes::MAX_CELLS {
            return None;
        }
        let output = if base == Base::Int && len >= 1024 {
            V::repeated_int(word, len)
        } else {
            let mut words = Vec::new();
            words.try_reserve_exact(len).ok()?;
            words.resize(len, word);
            V::packed(base, words, None)
        };
        if TRACE {
            self.report.calls += analysis.calls * len;
            self.report.grouped_steps += len;
            self.report.certified_steps += len;
            if MAP {
                self.report.mapped += len;
            } else {
                self.report.reduced += len;
            }
        }
        Some(output)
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
    // Finite is the unique item of a validation loop. Dot is the
    // unique product of a row and the fixed vector in a row map.
    Finite,
    Real(u64),
    Row,
    Vector,
    Fixed,
    Dot,
    Rows,
    DotCallback(u32),
    Empty,
    Products,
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
            V::Float(bits) => Some(Self::Real(*bits)),
            _ => None,
        }
    }

    fn combine(self, op: Arithmetic, rhs: Self) -> Option<Self> {
        use Arithmetic::*;
        match (self, op, rhs) {
            (Self::Prefix, Add, Self::One(x)) => return Some(Self::Appended(x)),
            (Self::Finite, Sub, Self::Finite) | (Self::Dot, Sub, Self::Dot) => {
                return Some(Self::Real(0));
            }
            (Self::Real(x), Eq, Self::Real(y))
                if f64::from_bits(x) == 0.0 && f64::from_bits(y) == 0.0 =>
            {
                return Some(Self::Truth(true));
            }
            _ => (),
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

// A dot callback has exactly one captured vector, either concrete
// or constructed from the current row of the enclosing map.
#[derive(Clone, Copy)]
enum Up<'a> {
    Values(&'a [V]),
    Fixed,
    Rows(usize),
}

struct Frame<'a> {
    start: u32,
    slots: Slots,
    up: Up<'a>,
}

struct Analysis<'a, 'p, const TRACE: bool> {
    vm: &'a Machine<'p, TRACE>,
    fuel: usize,
    calls: usize,
    tails: usize,
    primitives: usize,
    inner: usize,
}

impl<'a, 'p, const TRACE: bool> Analysis<'a, 'p, TRACE> {
    fn new(vm: &'a Machine<'p, TRACE>) -> Self {
        Self {
            vm,
            fuel: 64,
            calls: 0,
            tails: 0,
            primitives: 0,
            inner: 0,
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
            Src::Up(i) => match frame.up {
                Up::Values(values) => Fact::of(values.get(i as usize)?),
                Up::Fixed if i == 0 => Some(Fact::Fixed),
                Up::Rows(_) if i == 0 => Some(Fact::Rows),
                _ => None,
            },
            Src::Const(i) => Fact::of(self.vm.constants.get(i as usize)?),
            Src::Small(i) => Some(Fact::constant(i.into())),
            Src::Bit(b) => Some(Fact::Truth(b)),
            Src::Unit => Some(Fact::Inert),
            _ => None,
        }
    }

    fn call(&mut self, id: u32, up: Up<'_>, slots: Slots, depth: u8) -> Option<Fact> {
        let f = self.vm.p.functions.get(id as usize)?;
        if depth >= 8
            || f.strict != Some(id)
            || f.records != 0
            || !f.lists.is_empty()
            || f.next.is_some()
            || f.arity != slots.len()
        {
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
                // An inline finiteness test can carry a widening
                // instruction even when its input is already binary64.
                Widen(d, src, Src::Minimum(Base::Float), _) => {
                    let v @ (Fact::Dot | Fact::Finite | Fact::Real(_)) = read(src)? else {
                        return None;
                    };
                    (d, v)
                }
                Cast(d, src, i) => {
                    let v = read(src)?;
                    match (v, p.conversions.get(i as usize)?) {
                        (Fact::Row, Shape::List(item))
                            if matches!(item.as_ref(), Shape::Number(Base::Float)) =>
                        {
                            ()
                        }
                        (Fact::Fixed | Fact::Vector, Shape::Dense(Base::Float))
                        | (Fact::Finite | Fact::Real(_) | Fact::Dot, Shape::Number(Base::Float)) => {
                            ()
                        }
                        _ => return None,
                    }
                    (d, v)
                }
                Primitive(d, op, args, _) => {
                    let value = match (op, args.slice(p)) {
                        (Builtin::Vector, &[x]) if matches!(read(x)?, Fact::Row) => Fact::Vector,
                        (Builtin::Dot, &[x, y])
                            if matches!(
                                (read(x)?, read(y)?),
                                (Fact::Fixed, Fact::Vector) | (Fact::Vector, Fact::Fixed)
                            ) =>
                        {
                            Fact::Dot
                        }
                        _ => return None,
                    };
                    self.primitives += 1;
                    (d, value)
                }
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
                Closure(d, id, args) if matches!(frame.up, Up::Rows(_)) => {
                    let &[arg] = args.slice(p) else { return None };
                    let Fact::Vector = read(arg)? else {
                        return None;
                    };
                    (d, Fact::DotCallback(id))
                }
                Map(fun, acc) if self.inner == 0 => {
                    let Up::Rows(n) = frame.up else { return None };
                    let Fact::DotCallback(id) = read(fun)? else {
                        return None;
                    };
                    let Step(_, seq, pos, exit) = *p.code.get(pc + 1)? else {
                        return None;
                    };
                    if !matches!(read(Src::Local(acc))?, Fact::Empty)
                        || !matches!(read(pos)?, Fact::Number(Span(0, 0)))
                        || !matches!(read(seq)?, Fact::Rows)
                        || exit <= pc + 1
                    {
                        return None;
                    }
                    // Map certifies a complete Step loop. Its callback
                    // shares the outer budget but runs n times per row.
                    let mut inner = Analysis::new(self.vm);
                    inner.fuel = self.fuel;
                    let Fact::Dot = inner.call(id, Up::Fixed, smallvec![Fact::Row], depth)? else {
                        return None;
                    };
                    self.fuel = inner.fuel;
                    self.inner = n;
                    if TRACE {
                        self.calls += n * inner.calls;
                        self.tails += n * inner.tails;
                        self.primitives += n * inner.primitives;
                    }
                    pc = exit - 1;
                    (acc, Fact::Products)
                }
                Build(d, i)
                    if matches!(frame.up, Up::Rows(_))
                        && matches!(&p.products[i as usize], Product::List(xs) if xs.is_empty()) =>
                {
                    (d, Fact::Empty)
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
                    tail,
                } if args.count <= 4 => {
                    let values = args
                        .slice(p)
                        .iter()
                        .copied()
                        .map(read)
                        .collect::<Option<_>>()?;
                    self.tails += usize::from(tail);
                    (dest, self.call(id, Up::Values(&[]), values, depth)?)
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
