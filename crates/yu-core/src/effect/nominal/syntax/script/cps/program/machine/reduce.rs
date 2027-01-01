//! Sequential, checked maps and folds over unboxed words. No partial
//! application, register window or closure allocation per element.
//! The complete Step loop is the continuation for every other case.
use super::*;
use batch::Source;
use direct::Word;

use numeric::Body;

impl<const TRACE: bool> Machine<'_, TRACE> {
    // The callback is tested after all argument expressions have run.
    // Each specialization guards its own call and argument shapes.
    pub(super) fn traverse_numeric<const MAP: bool>(&mut self, fun: Src, acc: u32) -> Run<()> {
        let Instr::Step(_, sequence, Src::Local(position), exit) = self.p.code[self.pc] else {
            return Err(Invalid);
        };
        let dst = self.base + acc as usize;
        if self.used > self.depth || self.calls.last().is_some_and(|r| r.root == SCALAR) {
            return Ok(());
        }
        // An empty loop must never force an uninitialized global.
        let Ok(callee) = self.read(fun) else {
            return Ok(());
        };
        if !MAP
            && !TRACE
            && !self.debugging
            && matches!(
                self.regs[dst],
                V::Struct(_, true)
                    | V::Variant(_, false)
                    | V::Node(_)
                    | V::WideNode(_)
                    | V::Tuple(_, false)
                    | V::Small(_)
            )
            && matches!(self.regs[self.base + position as usize], V::Small(0))
            && let Some(result) = self.tree_fold(&callee, sequence, &self.regs[dst])
        {
            #[cfg(test)]
            {
                self.report.tree_folds += 1;
            }
            self.regs[dst] = result;
            self.pc = exit;
            return Ok(());
        }
        if !MAP
            && !TRACE
            && let Src::Local(src) = sequence
            && let V::List(0, rows) = &self.regs[self.base + src as usize]
            && let value::Sequence::Block(block) = &**rows
        {
            self.fold_lines(&callee, block.clone(), dst, position, exit);
            return Ok(());
        }
        // A packed row is a virtual product in a traversal, including
        // when a handler supplies either the callback or its arguments.
        if !TRACE
            && !self.debugging
            && matches!(self.regs[self.base + position as usize], V::Small(0))
            && (!MAP || self.regs[dst].len().ok() == Some(0))
            && !matches!(sequence, Src::Local(i) if matches!(self.regs[self.base + i as usize], V::Range(_)))
            && let Some(done) = self.ssa_products::<MAP>(fun, acc, sequence, exit)
        {
            return done;
        }
        let (id, up) = match &callee {
            V::Function(id) => (*id, &[][..]),
            V::Closure(id, c) if c.guard.is_none() => (*id, c.captures.as_slice()),
            V::Crossed(..) | V::Partial(_) if !MAP && !TRACE => {
                return self
                    .ssa_fold(fun, acc, sequence, position, exit)
                    .unwrap_or(Ok(()));
            }
            _ => return Ok(()),
        };
        if MAP
            && !TRACE
            && !self.debugging
            && self.crossings == 0
            && matches!(self.regs[self.base + position as usize], V::Small(0))
            && self.regs[dst].len()? == 0
            && let Some(pairs) = self.map_pairs(id, up, sequence)
        {
            #[cfg(test)]
            {
                self.report.pair_maps += 1;
            }
            self.regs[dst] = pairs;
            self.pc = exit;
            return Ok(());
        }
        if !MAP
            && !TRACE
            && !self.debugging
            && up.is_empty()
            && let Some(value) = self.integer_range(
                id,
                sequence,
                dst,
                matches!(callee, V::Function(_))
                    && matches!(self.regs[self.base + position as usize], V::Small(0)),
            )
        {
            #[cfg(test)]
            {
                self.report.wide_folds += 1;
            }
            self.regs[dst] = value;
            self.pc = exit;
            return Ok(());
        }
        if !MAP && let V::Tuple(fields, false) = &self.regs[dst] {
            let fields = fields.clone();
            if let Some(result) = self.carry_fields(id, up, sequence, &fields) {
                self.regs[dst] = result;
                self.pc = exit;
            }
            return Ok(());
        }
        let mut value = if MAP {
            Word::Unit
        } else if let Some(x) = Word::number(&self.regs[dst]) {
            x
        } else if self.regs[dst].is_list() {
            Word::Unit
        } else {
            return Ok(());
        };
        let f = &self.p.functions[id as usize];
        if f.arity != (if MAP { 1 } else { 2 }) {
            return Ok(());
        }
        // A numeric unary callback may bind the fixed arguments of a tail loop.
        let recursive = || {
            if !f.numeric
                || (MAP && self.p.starts_request(f.pc))
                || (!MAP && matches!(self.p.code[f.pc], Instr::Closure(..) | Instr::Jump(_)))
            {
                return true;
            }
            if !matches!(f.entry, Entry::Code) {
                return false;
            }
            let Instr::Call { function, args, .. } = self.p.code[f.pc] else {
                return false;
            };
            if cfg!(all(feature = "jit", target_pointer_width = "64")) {
                return true;
            }
            if MAP || args.count != 1 {
                return !MAP && args.count >= 2;
            }
            let Src::Function(g) = function else {
                return false;
            };
            let pc = self.p.functions[g as usize].pc;
            matches!(self.p.code.get(pc), Some(Instr::Call { tail: true, .. }))
                || self.p.starts_request(pc)
        };
        if !TRACE
            && recursive()
            && (!MAP || self.regs[dst].len().ok() == Some(0))
            && self
                .recursive_items::<MAP>(
                    id,
                    up,
                    sequence,
                    value,
                    dst,
                    exit,
                    matches!(callee, V::Function(_))
                        && matches!(self.regs[self.base + position as usize], V::Small(0)),
                )
                .is_some()
        {
            return Ok(());
        }
        if matches!(value, Word::Unit) {
            if (MAP || self.regs[dst].len()? == 0)
                && let Some(result) = self.translate_range::<MAP>(id, up, sequence)
            {
                self.regs[dst] = result;
                self.pc = exit;
                return Ok(());
            }
            if !MAP {
                if let Some(result) = self.select_rows(id, up, sequence, dst) {
                    self.regs[dst] = result;
                    self.pc = exit;
                }
                return Ok(());
            }
        }
        if !f.numeric {
            let dots = if MAP {
                self.map_dots(id, up, sequence)
                    .or_else(|| self.map_text(id, up, sequence, dst, position))
            } else {
                None
            };
            if let Some(result) = dots
                .or_else(|| self.nested::<MAP>(id, up, sequence, value))
                .or_else(|| self.indexed::<MAP>(id, up, sequence, value))
            {
                self.regs[dst] = result;
                self.pc = exit;
            } else if !MAP && let Some(done) = self.ssa_fold(fun, acc, sequence, position, exit) {
                return done;
            }
            return Ok(());
        }
        let input = sequence;
        let sequence = self.read(sequence)?;
        let Some((source, length)) = Source::from(&sequence) else {
            return Ok(());
        };
        // A closed real map can stay in its scalar plan indefinitely.
        // A scalar helper cannot bind columns from captured products.
        // Try these traversals first, once, with the complete input.
        let long = (256..=lanes::MAX_CELLS).contains(&length);
        let tried_columns = long
            && ((MAP
                && matches!(source.word(0), Some(Word::Float(_)))
                && real::Plan::get(self.p, f).is_some_and(|plan| !plan.tuple))
                || up
                    .iter()
                    .any(|v| matches!(v, V::List(..) | V::Record(..) | V::Struct(..))));
        if tried_columns
            && let Some(result) = self.with_columns(
                id,
                up,
                &source,
                length,
                (!MAP).then_some(value).as_slice(),
                None,
            )
        {
            self.regs[dst] = result;
            self.pc = exit;
            return Ok(());
        }
        // Keep the established column paths first. Captured functions
        // and aggregate values otherwise need a callback at every item.
        let tried_ssa = !MAP
            && up.iter().any(|x| {
                matches!(
                    x,
                    V::Function(_) | V::Closure(..) | V::List(..) | V::Struct(..) | V::Record(..)
                )
            });
        if tried_ssa && let Some(done) = self.ssa_fold(fun, acc, input, position, exit) {
            return done;
        }
        // Use the original Push buffer. It belongs to this invocation,
        // and an ordinary Step may still capture it after a partial run.
        let mut output = if MAP {
            let Some(buffer) = self.regs[dst].push_buffer() else {
                return Ok(());
            };
            Some(buffer)
        } else {
            None
        };
        let mut body = Body::new(self.p, &self.constants, id, up);
        let mut done = 0;
        let mut attempted = false;
        let mut grouped = None;
        while done < length {
            let Some(item) = source.word(done) else { break };
            let result = if MAP {
                body.step::<TRACE, 1>(&mut self.words, &mut self.numeric_stack, [item])
            } else {
                body.step::<TRACE, 2>(&mut self.words, &mut self.numeric_stack, [value, item])
            };
            let Some((next, repeated)) = result else {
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
            if let Some((xs, has)) = &mut output {
                let v = next.expand();
                has.add(&v, xs.is_empty());
                xs.push_back(v);
            } else {
                value = next;
            }
            done += 1;
            // One private attempt per traversal. If it fails, the
            // scalar loop still owns exactly the committed prefix.
            let remaining = length - done;
            if !attempted
                && remaining >= 256
                && let Some((plan, words)) = self.numeric_stack.verified(id)
            {
                attempted = true;
                if let Some(block) = self.lanes.get_or_insert_with(Default::default).traverse(
                    plan,
                    words,
                    &source,
                    done,
                    remaining,
                    (!MAP).then_some(value),
                    output.as_ref().map(|(xs, _)| &**xs),
                ) {
                    if TRACE {
                        self.report.grouped_steps += remaining;
                        block.route.count(&mut self.report, remaining);
                        self.report.nested_numeric += block.calls;
                        self.report.callback_plans += remaining;
                        self.report.repeated_steps += remaining;
                        self.report.numeric_calls += block.calls;
                        self.report.calls += block.calls;
                        self.report.tails += block.tails;
                    }
                    grouped = Some(block.result);
                    done = length;
                }
            }
        }
        drop(body);
        // An ordinary numeric caller can fail on a strict helper whose
        // primitive is only supported in a traversal. Nothing has been
        // committed if the first step failed. Never restart a prefix.
        if done == 0
            && long
            && !tried_columns
            && let Some(result) = self.with_columns(
                id,
                up,
                &source,
                length,
                (!MAP).then_some(value).as_slice(),
                None,
            )
        {
            self.regs[dst] = result;
            self.pc = exit;
            return Ok(());
        }
        if !MAP
            && !tried_ssa
            && done == 0
            && let Some(done) = self.ssa_fold(fun, acc, input, position, exit)
        {
            return done;
        }
        if TRACE {
            if MAP {
                self.report.mapped += done;
                self.report.numeric_calls += done;
            } else {
                self.report.reduced += done;
            }
            self.report.calls += done;
        }
        // RegisterCalls.reduce_checked and map_checked. Leave the
        // first uncommitted element and the whole suffix to Step.
        if done != 0 {
            if let Some(result) = grouped {
                self.regs[dst] = result;
            } else if !MAP {
                self.regs[dst] = value.expand();
            }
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
