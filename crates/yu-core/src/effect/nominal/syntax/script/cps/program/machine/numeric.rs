//! Pure scalar entries share the same instructions with ordinary
//! calls. Only the private word window is written until a result is
//! available. On a miss the original argument locations are still live.
use super::*;
use direct::Word;
mod callbacks;
mod calls;
mod plans;
pub(super) use calls::Stack;

impl<const TRACE: bool> Machine<'_, TRACE> {
    // Read immediate operands without cloning a general value. A
    // Take operand can be left in place only on this path: a machine
    // number owns no storage and cannot keep an alias alive.
    #[inline]
    pub(super) fn number_operand(&self, src: Src) -> Option<Word> {
        match src {
            Src::Local(i) | Src::Take(i) => Word::number(&self.regs[self.base + i as usize]),
            Src::Up(i) => {
                let V::Closure(_, f) = &self.regs[self.base] else {
                    return None;
                };
                Word::number(&f.captures[i as usize])
            }
            Src::Const(i) => Word::number(&self.constants[i as usize]),
            Src::Global(i) => Word::number(self.globals[i as usize].as_ref()?),
            Src::Bit(b) => Some(Word::Bit(b)),
            Src::Small(i) => Some(Word::Int(i.into())),
            _ => None,
        }
    }

    // The ordinary interpreter also executes integer code between
    // effects. Use the same checked operation as the direct path.
    #[inline(always)]
    pub(super) fn scalar_binary(&self, x: Src, op: Arithmetic, y: Src) -> Option<Word> {
        let int = |src| match src {
            Src::Small(i) => Some(i64::from(i)),
            Src::Local(i) | Src::Take(i) => match self.regs[self.base + i as usize] {
                V::Small(n) => Some(n),
                _ => None,
            },
            _ => None,
        };
        if let Some(a) = int(x)
            && let Some(b) = int(y)
        {
            return Word::whole(a, op, b);
        }
        self.mixed_binary(x, op, y)
    }

    #[inline(never)]
    fn mixed_binary(&self, x: Src, op: Arithmetic, y: Src) -> Option<Word> {
        self.number_operand(x)?.binary(op, self.number_operand(y)?)
    }

    // RegisterCalls.checked_block. The caller has excluded protected
    // and depth-counted calls, including the closed scalar convention.
    pub(super) fn numeric(
        &mut self,
        dst: u32,
        id: u32,
        up: &[V],
        args: Args,
        tail: bool,
    ) -> Option<()> {
        if tail
            && !matches!(self.p.code.get(self.pc), Some(&Instr::Return(Src::Local(i))) if i == dst)
        {
            return None;
        }
        self.words.clear();
        self.words.push(Word::Unit);
        for &x in args.slice(self.p) {
            self.words.push(self.number_operand(x)?);
        }
        self.numeric_stack.begin();
        let f = &self.p.functions[id as usize];
        let result = if let Some(plan) =
            self.numeric_stack
                .real::<TRACE>(self.p, f, &self.words[1..], false)
        {
            let value = |i: u8| Word::Float(self.numeric_stack.reals[i as usize]);
            if plan.tuple {
                let start = self.words.len();
                self.words.extend(plan.outputs.iter().copied().map(value));
                ResultSlots::Fields(start)
            } else {
                ResultSlots::One(value(plan.outputs[0]))
            }
        } else {
            Body::new(self.p, &self.constants, id, up).run::<TRACE>(
                &mut self.words,
                &mut self.numeric_stack,
                false,
            )?
        };
        match result {
            ResultSlots::One(x) => self.write(dst, x.expand()),
            ResultSlots::Fields(begin) => {
                let values = self.words[begin..].iter().copied().map(Word::expand);
                if self.receives(self.pc, dst, (self.words.len() - begin) as u32) {
                    self.regs.truncate(self.base + dst as usize);
                    self.regs.extend(values);
                    self.pc += 1;
                    if TRACE {
                        self.report.tuple_windows += 1;
                    }
                } else {
                    let v = V::components(values.collect());
                    self.write(dst, v);
                }
            }
        }
        if TRACE {
            self.report.calls += 1 + self.numeric_stack.calls;
            self.report.numeric_calls += 1 + self.numeric_stack.calls;
            self.report.nested_numeric += self.numeric_stack.calls;
            self.report.real_plans += self.numeric_stack.plans;
            self.report.callback_plans += usize::from(self.numeric_stack.specialized);
            self.report.tails += usize::from(tail) + self.numeric_stack.tails;
        }
        Some(())
    }
}

pub(super) struct Body<'a> {
    p: &'a Program,
    constants: &'a [V],
    id: u32,
    up: &'a [V],
    repeated: bool,
    borrowed: SmallVec<[&'a V; 16]>,
}

enum ResultSlots {
    One(Word),
    Fields(usize),
}

impl<'a> Body<'a> {
    pub(super) fn new(p: &'a Program, constants: &'a [V], id: u32, up: &'a [V]) -> Self {
        Self {
            p,
            constants,
            id,
            up,
            repeated: false,
            borrowed: SmallVec::new(),
        }
    }

    #[inline]
    pub(super) fn step<const TRACE: bool, const N: usize>(
        &mut self,
        words: &mut Vec<Word>,
        stack: &mut Stack,
        args: [Word; N],
    ) -> Option<(Word, bool)> {
        // The body and its immutable captures live for exactly one
        // traversal. No general call can run between successful steps.
        if self.repeated
            && let Some((value, calls, tails)) = stack.cache.repeat::<TRACE, N>(self.id, args)
        {
            if TRACE {
                stack.calls = calls;
                stack.tails = tails;
            }
            return Some((value, true));
        }
        stack.begin();
        if N == 1
            && let Some(plan) =
                stack.real::<TRACE>(self.p, &self.p.functions[self.id as usize], &args, true)
        {
            self.repeated = false;
            return Some((Word::Float(stack.reals[plan.outputs[0] as usize]), false));
        }
        words.clear();
        words.push(Word::Unit);
        words.extend(args);
        let ResultSlots::One(x) = self.run::<TRACE>(words, stack, true)? else {
            return None;
        };
        self.repeated = stack.specialized;
        Some((x, false))
    }

    #[inline(always)]
    fn read(&mut self, words: &[Word], stack: &Stack, x: Src) -> Option<Word> {
        match x {
            Src::Const(i) => Word::number(&self.constants[i as usize]),
            Src::Up(i) => self.captured(words[0], stack, i as usize),
            Src::Local(0) | Src::Take(0) | Src::Peer(_) => None,
            _ => Word::get(words, 0, x),
        }
    }

    fn run<const TRACE: bool>(
        &mut self,
        words: &mut Vec<Word>,
        stack: &mut Stack,
        traversal: bool,
    ) -> Option<ResultSlots> {
        self.borrowed.clear();
        let p = self.p;
        let id = self.id;
        if (traversal || !self.up.is_empty())
            && let Some((value, calls, tails)) =
                stack.cache.run::<TRACE>(p, id, self.up, &words[1..])
        {
            stack.specialized = true;
            if TRACE {
                stack.calls = calls;
                stack.tails = tails;
            }
            return Some(ResultSlots::One(value));
        }
        let mut pc = p.functions[id as usize].pc;
        let mut base = 0;
        loop {
            let mut read = |x| self.read(&words[base..], stack, x);
            let (dst, word) = match p.code[pc] {
                Instr::Return(x) => {
                    let value = read(x)?;
                    let Some(frame) = stack.frames.pop() else {
                        let value = value.result()?;
                        if traversal || !self.borrowed.is_empty() {
                            stack.cache.observe::<TRACE>(p, id, self.up);
                        }
                        return Some(ResultSlots::One(value));
                    };
                    words.truncate(base);
                    words.push(value);
                    base = frame.base;
                    // A returned function may refer to this suffix.
                    // Keep it until a scalar exits the enclosing call.
                    if value.result().is_some() {
                        stack.captures.truncate(frame.keep);
                        self.borrowed.truncate(frame.borrowed);
                    }
                    pc = frame.pc;
                    continue;
                }
                Instr::Call {
                    dest,
                    function,
                    args,
                    tail,
                    edge: Edge::Ordinary,
                } => {
                    let target = read(function)?;
                    let frame = self.frame(base, pc, stack);
                    (base, pc) =
                        self.push::<TRACE>(words, stack, frame, dest, target, args, tail)?;
                    continue;
                }
                Instr::Closure(dst, id, up) => (
                    dst,
                    self.close(stack, &words[base..], Word::Function(id), up)?,
                ),
                Instr::SelectWidths(dst, f, up) => {
                    let target = read(f)?;
                    (dst, self.close(stack, &words[base..], target, up)?)
                }
                Instr::Project(dst, x, key) => {
                    let Projection::Named(name) = &p.projections[key as usize] else {
                        return None;
                    };
                    let Word::Borrowed(i) = read(x)? else {
                        return None;
                    };
                    let value = self.borrowed[i as usize].named_field(name).ok()?;
                    (dst, self.import(value)?)
                }
                Instr::Argument(dst, f, x, ready) => {
                    let target = read(f)?;
                    if !self.entry(stack, target)?.numeric {
                        return None;
                    }
                    let x = self.read(&words[base..], stack, x)?;
                    if !ready {
                        let frame = self.frame(base, pc, stack);
                        (base, pc) = self.push::<TRACE>(
                            words,
                            stack,
                            frame,
                            dst,
                            x,
                            Args::default(),
                            false,
                        )?;
                        continue;
                    }
                    (dst, x)
                }
                Instr::Build(_, index) if stack.frames.is_empty() => {
                    let Product::Tuple(fields) = p.products[index as usize] else {
                        return None;
                    };
                    let start = words.len();
                    for &src in fields.slice(p) {
                        words.push(self.read(&words[..start], stack, src)?.result()?);
                    }
                    return Some(ResultSlots::Fields(start));
                }
                Instr::Unless(x, to) => {
                    let Word::Bit(b) = read(x)? else { return None };
                    pc = if b { pc + 1 } else { to };
                    continue;
                }
                Instr::Jump(to) => {
                    pc = to;
                    continue;
                }
                Instr::Copy(dst, x) => (dst, read(x)?),
                Instr::Not(dst, x) => {
                    let Word::Bit(b) = read(x)? else { return None };
                    (dst, Word::Bit(!b))
                }
                Instr::Binary(dst, op, x, y) => (dst, read(x)?.binary(op, read(y)?)?),
                Instr::Cast(dst, x, id) => {
                    let x = read(x)?;
                    match p.conversions[id as usize] {
                        Shape::Number(base) => (dst, x.cast(base)?),
                        Shape::Callback(id) => (dst, self.adapter(stack, id, x)?),
                        _ => return None,
                    }
                }
                Instr::Width(dst, id) => {
                    let rule = &p.widths[id as usize];
                    if rule.owner != Src::Local(0) {
                        return None;
                    }
                    let owner = words[base];
                    let function = match owner {
                        Word::Unit => &p.functions[self.id as usize],
                        _ => self.entry(stack, owner)?,
                    };
                    let incoming = match self.captured(owner, stack, function.lexical + rule.slot) {
                        Some(Word::Width(_, tag)) => tag,
                        _ => None,
                    };
                    let (bound, tag) = rule
                        .choose(p, incoming, |x| {
                            self.read(&words[base..], stack, x)
                                .and_then(Word::bound)
                                .ok_or(())
                        })
                        .ok()?;
                    (dst, Word::Width(bound, tag))
                }
                Instr::Widen(dst, x, source, _) => {
                    let tag = match read(source)? {
                        Word::Minimum(Base::Int) => None,
                        Word::Minimum(b) => Some(b),
                        Word::Width(_, tag) => tag,
                        _ => return None,
                    };
                    let v = read(x)?;
                    let x = match (v, tag) {
                        (Word::Int(_), Some(b)) => v.cast(b)?,
                        _ => v,
                    };
                    (dst, x)
                }
                _ => return None,
            };
            words.truncate(base + dst as usize);
            words.push(word);
            pc += 1;
        }
    }
}

impl Word {
    fn bound(self) -> Option<Union> {
        Some(match self {
            Self::Int(_) => Union::atom(Base::Int),
            Self::Float(_) => Union::atom(Base::Float),
            Self::Bit(_) => Union::atom(Base::Bool),
            Self::Width(bound, _) => bound,
            _ => return None,
        })
    }

    pub(super) fn cast(self, base: Base) -> Option<Self> {
        match (self, base) {
            (Self::Int(_), Base::Int)
            | (Self::Float(_), Base::Float)
            | (Self::Bit(_), Base::Bool) => Some(self),
            (Self::Int(_), Base::Float) => Some(Self::Float(self.expand().exact_real()?.to_bits())),
            _ => None,
        }
    }

    fn result(self) -> Option<Self> {
        match self {
            Self::Int(_) | Self::Float(_) | Self::Bit(_) => Some(self),
            _ => None,
        }
    }
}
