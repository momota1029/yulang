//! Skip only successful iterations of the original Step. For an
//! early exit, the VM runs the marked item with the original handler.
use super::*;
use real::loops::{self, Action};

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn checked_loop(
        &mut self,
        source: &Source,
        len: usize,
        item: u32,
        position: u32,
        exit: usize,
    ) -> Option<()> {
        let pos = self.base + position as usize;
        if !matches!(self.regs.get(pos)?, V::Small(0)) {
            return None;
        }
        // The sequence and position are not invariant inputs to a
        // callback. Leave both out of the available enclosing frame.
        let outer = self.regs.get(self.base..pos.checked_sub(1)?)?;
        let (action, bound) =
            loops::prepare::<TRACE>(self.p, self.pc + 2, item, exit, &self.globals, outer)?;
        let (slot, seed) = match action {
            Action::Check => (None, Some(Word::Int(0))),
            Action::First => (None, None),
            Action::Update(r) => {
                let slot = self.cell(r).ok()?;
                let old = self.regs.get(slot)?;
                if bound.values.iter().any(|&v| std::ptr::eq(v, old)) {
                    return None;
                }
                (Some(slot), Some(Word::number(old)?))
            }
        };

        // A search can end near the start of a very large input.
        // Grow the windows while the prefix stays silent. Until every
        // required window succeeds even the counters stay private.
        let engine = self.lanes.get_or_insert_with(Default::default);
        let mut done = 0;
        let mut width = if action == Action::First { 4096 } else { len };
        let mut delta = Report::default();
        while done < len {
            let n = width.min(len - done);
            let goal = if action == Action::First {
                gather::Goal::First
            } else {
                gather::Goal::Values(None)
            };
            let block = engine.aligned(&bound, source, done..done + n, seed.as_slice(), goal)?;
            let committed = match (action, &block.result) {
                (Action::First, V::Small(k)) => usize::try_from(*k).ok().filter(|&k| k <= n)?,
                (Action::First, flags) => {
                    let (Source::Bits(flags), count) = Source::from(flags)? else {
                        return None;
                    };
                    if count != n {
                        return None;
                    }
                    flags.iter().position(|&f| f != 0).unwrap_or(n)
                }
                _ => n,
            };
            if TRACE {
                block.route.count(&mut delta, committed);
                delta.calls += block.calls / n * committed;
                delta.tails += block.tails / n * committed;
            }
            done += committed;
            if let Some(i) = slot {
                // A single full fold with the original scalar type.
                self.regs[i] = block.result;
                break;
            }
            if committed < n {
                break;
            }
            width *= 2;
        }
        if done == len {
            self.pc = exit;
        } else {
            self.regs[pos] = V::Small(done as i64);
        }
        if TRACE {
            self.report.grouped_steps += done;
            self.report.checked_steps += done;
            self.report.native_steps += delta.native_steps;
            self.report.certified_steps += delta.certified_steps;
            self.report.streamed_steps += delta.streamed_steps;
            self.report.rounded_steps += delta.rounded_steps;
            self.report.calls += delta.calls;
            self.report.numeric_calls += delta.calls;
            self.report.tails += delta.tails;
        }
        Some(())
    }
}
