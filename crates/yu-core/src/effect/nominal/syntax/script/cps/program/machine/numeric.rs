//! Pure scalar entries share the same instructions with ordinary
//! calls. Only the private word window is written until a result is
//! available. On a miss the original argument locations are still live.
use super::*;
use direct::Word;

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
        match body.run(&mut self.words, f.pc)? {
            ResultSlots::One(x) => self.write(dst, x.expand()),
            ResultSlots::Tuple(fields) => {
                // Read every component before exposing the first one.
                let begin = self.words.len();
                for &src in fields.slice(self.p) {
                    self.words
                        .push(body.read(&self.words[..begin], src)?.result()?);
                }
                let values = self.words[begin..].iter().copied().map(Word::expand);
                if self.receives(self.pc, dst, fields.count) {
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
            self.report.calls += 1;
            self.report.numeric_calls += 1;
            self.report.tails += usize::from(tail);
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
    Tuple(Args),
}

impl Body<'_> {
    pub(super) fn step(
        &self,
        words: &mut Vec<Word>,
        pc: usize,
        acc: Word,
        item: Word,
    ) -> Option<Word> {
        words.clear();
        words.extend([Word::Unit, acc, item]);
        match self.run(words, pc)? {
            ResultSlots::One(x) => Some(x),
            ResultSlots::Tuple(_) => None,
        }
    }

    #[inline(always)]
    fn read(&self, words: &[Word], x: Src) -> Option<Word> {
        match x {
            Src::Const(i) => Word::number(&self.constants[i as usize]),
            Src::Up(i) => match self.up.get(i as usize)? {
                V::Width(bound, tag) => Some(Word::Width(*bound, *tag)),
                v => Word::number(v),
            },
            Src::Local(0) | Src::Take(0) => None,
            _ => Word::get(words, 0, x),
        }
    }

    fn run(&self, words: &mut Vec<Word>, mut pc: usize) -> Option<ResultSlots> {
        loop {
            let read = |x| self.read(words, x);
            let (dst, word) = match self.p.code[pc] {
                Instr::Return(x) => return Some(ResultSlots::One(read(x)?.result()?)),
                Instr::Build(_, index) => {
                    let Product::Tuple(fields) = self.p.products[index as usize] else {
                        return None;
                    };
                    return Some(ResultSlots::Tuple(fields));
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
                    let (bound, tag) = rule
                        .choose(self.p, self.up, |x| read(x).and_then(Word::bound).ok_or(()))
                        .ok()?;
                    (dst, Word::Width(bound, tag))
                }
                Instr::Widen(dst, x, slot) => {
                    let Word::Width(_, tag) = read(slot)? else {
                        return None;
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
            words.truncate(dst as usize);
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
