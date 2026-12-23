//! Sequential, checked recurrence over unboxed words. No partial
//! application, register window or closure allocation per element.
//! The complete Step loop is the continuation for every other case.
use super::*;
use batch::Source;
use direct::Word;

use numeric::Body;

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
        if f.arity != 2 || !f.numeric {
            return Ok(());
        }
        let sequence = self.read(sequence)?;
        let Some((source, length)) = Source::from(&sequence) else {
            return Ok(());
        };
        let mut body = Body::new(self.p, &self.constants, id, up);
        let mut done = 0;
        while done < length {
            let Some(item) = source.word(done) else { break };
            let Some((next, repeated)) =
                body.step::<TRACE>(&mut self.words, &mut self.numeric_stack, value, item)
            else {
                break;
            };
            if TRACE {
                self.report.nested_numeric += self.numeric_stack.calls;
                self.report.real_plans += self.numeric_stack.plans;
                self.report.callback_plans += usize::from(self.numeric_stack.specialized);
                self.report.repeated_steps += usize::from(repeated);
                self.report.numeric_calls += self.numeric_stack.calls;
                self.report.calls += self.numeric_stack.calls;
                self.report.tails += self.numeric_stack.tails;
            }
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
