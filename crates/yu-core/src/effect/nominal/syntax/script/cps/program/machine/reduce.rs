//! Sequential, checked recurrence over unboxed words. No partial
//! application, register window or closure allocation per element.
//! The complete Step loop is the continuation for every other case.
use super::*;
use batch::Source;
use direct::Word;

struct Body<'a> {
    code: &'a [Instr],
    constants: &'a [V],
    up: &'a [V],
}

impl Body<'_> {
    fn step(&self, words: &mut Vec<Word>, acc: Word, item: Word) -> Option<Word> {
        words.clear();
        words.extend([Word::Unit, acc, item]);
        for &instr in self.code {
            let read = |x| match x {
                Src::Const(i) => Word::number(&self.constants[i as usize]),
                Src::Up(i) => Word::number(self.up.get(i as usize)?),
                Src::Local(0) => None,
                _ => Word::get(words, 0, x),
            };
            let (dst, word) = match instr {
                Instr::Return(x) => {
                    return match read(x)? {
                        x @ (Word::Int(_) | Word::Float(_) | Word::Bit(_)) => Some(x),
                        _ => None,
                    };
                }
                Instr::Copy(dst, x) => (dst, read(x)?),
                Instr::Binary(dst, op, x, y) => (dst, read(x)?.binary(op, read(y)?)?),
                _ => return None,
            };
            words.truncate(dst as usize);
            words.push(word);
        }
        None
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    // The callback is tested after all argument expressions have run.
    // A computing stage, a protected call, a user operation or a
    // recursive dependency always keeps the original control flow.
    pub(super) fn reduce(&mut self, fun: Src, acc: u32) -> Run<()> {
        let Instr::Step(_, sequence, Src::Local(position), exit) = self.p.code[self.pc] else {
            return Err(Invalid);
        };
        let dst = self.base + acc as usize;
        let Some(mut value) = Word::number(&self.regs[dst]) else {
            return Ok(());
        };
        if self.used > self.depth || self.calls.last().is_some_and(|r| r.root == SCALAR) {
            return Ok(());
        }
        // An empty loop must never force an uninitialized global.
        let Ok(callee) = self.read(fun) else {
            return Ok(());
        };
        let (id, up) = match &callee {
            V::Function(id) => (*id, &[][..]),
            V::Closure(id, c) if c.guard.is_none() => (*id, c.captures.as_slice()),
            _ => return Ok(()),
        };
        let f = &self.p.functions[id as usize];
        if f.arity != 2 || f.strict != Some(id) || f.next.is_some() {
            return Ok(());
        }
        let sequence = self.read(sequence)?;
        let Some((source, length)) = Source::from(&sequence) else {
            return Ok(());
        };
        let body = Body {
            code: &self.p.code[f.pc..],
            constants: &self.constants,
            up,
        };
        let mut done = 0;
        while done < length {
            let Some(item) = source.word(done) else { break };
            let Some(next) = body.step(&mut self.words, value, item) else {
                break;
            };
            value = next;
            done += 1;
        }
        if TRACE {
            self.report.reduced += done;
            self.report.calls += done;
        }
        // RegisterCalls.reduce_checked. Commit only the prefix whose
        // transitions fit, and leave the next element to Step.
        if done != 0 {
            self.regs[dst] = value.expand();
            if done == length {
                self.pc = exit;
            } else {
                self.regs[self.base + position as usize] =
                    V::Small(i64::try_from(done).map_err(|_| Invalid)?);
            }
        }
        Ok(())
    }
}
