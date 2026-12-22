//! Pure scalar entries share the same instructions with ordinary
//! calls. Only the private word window is written until a result is
//! available. On a miss the original argument locations are still live.
use super::*;
use direct::Word;
mod calls;
use calls::Frame;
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

    // RegisterCalls.checked_block. The caller has excluded protected
    // and depth-counted calls, including the closed scalar convention.
    pub(super) fn numeric(
        &mut self,
        dst: u32,
        f: &Function,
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
        let body = Body {
            p: self.p,
            constants: &self.constants,
            up,
        };
        self.numeric_stack.begin();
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
            body.run::<TRACE>(&mut self.words, &mut self.numeric_stack, f.pc)?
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
            self.report.tails += usize::from(tail) + self.numeric_stack.tails;
        }
        Some(())
    }
}

pub(super) struct Body<'a> {
    pub(super) p: &'a Program,
    pub(super) constants: &'a [V],
    pub(super) up: &'a [V],
}

enum ResultSlots {
    One(Word),
    Fields(usize),
}

impl Body<'_> {
    pub(super) fn step<const TRACE: bool>(
        &self,
        words: &mut Vec<Word>,
        stack: &mut Stack,
        pc: usize,
        acc: Word,
        item: Word,
    ) -> Option<Word> {
        words.clear();
        words.extend([Word::Unit, acc, item]);
        stack.begin();
        match self.run::<TRACE>(words, stack, pc)? {
            ResultSlots::One(x) => Some(x),
            ResultSlots::Fields(_) => None,
        }
    }

    #[inline(always)]
    fn read(&self, words: &[Word], stack: &Stack, x: Src) -> Option<Word> {
        match x {
            Src::Const(i) => Word::number(&self.constants[i as usize]),
            Src::Up(i) => self.captured(words[0], stack, i as usize),
            Src::Local(0) | Src::Take(0) | Src::Peer(_) | Src::Function(_) => None,
            _ => Word::get(words, 0, x),
        }
    }

    fn run<const TRACE: bool>(
        &self,
        words: &mut Vec<Word>,
        stack: &mut Stack,
        mut pc: usize,
    ) -> Option<ResultSlots> {
        let mut base = 0;
        loop {
            let read = |x| self.read(&words[base..], stack, x);
            let (dst, word) = match self.p.code[pc] {
                Instr::Return(x) => {
                    let value = read(x)?.result()?;
                    let Some(frame) = stack.frames.pop() else {
                        return Some(ResultSlots::One(value));
                    };
                    words.truncate(base);
                    words.push(value);
                    base = frame.base;
                    stack.captures.truncate(frame.keep);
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
                    let frame = Frame {
                        base,
                        pc: pc + 1,
                        keep: stack.captures.len(),
                    };
                    (base, pc) =
                        self.push::<TRACE>(words, stack, frame, dest, function, args, tail)?;
                    continue;
                }
                Instr::Closure(dst, id, up) => (dst, self.close(stack, &words[base..], id, up)?),
                Instr::Build(_, index) if stack.frames.is_empty() => {
                    let Product::Tuple(fields) = self.p.products[index as usize] else {
                        return None;
                    };
                    let start = words.len();
                    for &src in fields.slice(self.p) {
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
                    let Shape::Number(base) = self.p.conversions[id as usize] else {
                        return None;
                    };
                    (dst, read(x)?.cast(base)?)
                }
                Instr::Width(dst, id) => {
                    let rule = &self.p.widths[id as usize];
                    if rule.owner != Src::Local(0) {
                        return None;
                    }
                    let incoming = match self.captured(words[base], stack, rule.slot) {
                        Some(Word::Width(_, tag)) => tag,
                        _ => None,
                    };
                    let (bound, tag) = rule
                        .choose(self.p, incoming, |x| {
                            read(x).and_then(Word::bound).ok_or(())
                        })
                        .ok()?;
                    (dst, Word::Width(bound, tag))
                }
                Instr::Widen(dst, x, source) => {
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

    fn cast(self, base: Base) -> Option<Self> {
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
