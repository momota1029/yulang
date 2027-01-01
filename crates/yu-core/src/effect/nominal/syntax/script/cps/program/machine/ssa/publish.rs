//! All three traversals use one transactional boundary. A cut discards
//! the producer, including pending callback returns. Once any VM state
//! changes, a failed return propagates its error and cannot retry.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Finish {
    Loop(usize),
    Fold(u32, usize),
    Map(u32, usize),
    Return,
}

impl<const T: bool> Machine<'_, T> {
    pub(super) fn execute_ssa(
        &mut self,
        site: Site,
        start: i64,
        len: usize,
        cost: usize,
        finish: Finish,
    ) -> Option<Run<()>> {
        if !(64..=lanes::MAX_CELLS).contains(&len) {
            return None;
        }
        start.checked_add((len - 1) as i64)?;
        let remaining = self.depth.checked_sub(self.used)?.checked_sub(cost)?;
        let (body, mut args) = self.ssa_plan(site)?;
        if remaining < body.depth {
            return None;
        }
        let mut output = collect::Output::new(&body, len)?;
        if !body.arrays.is_empty() {
            // Bound all copies and spare capacity together. Large inputs
            // with only a few visits should remain on the ordinary path.
            let mut budget = (len * 16).clamp(4096, lanes::MAX_CELLS);
            args.memory.try_reserve_exact(body.arrays.len()).ok()?;
            for array in &body.arrays {
                let input = self.regs.get(self.base.checked_add(array.offset)?)?;
                args.memory
                    .push(array.bind(input, len, &mut budget, body.can_break)?);
            }
        }
        let Some((outcome, native)) =
            body.evaluate(start, len, &mut args, output.words(), self.report)
        else {
            self.report.ssa_rollbacks += 1;
            return None;
        };
        let steps = match outcome {
            Outcome::Done | Outcome::Break { .. } => {
                let (steps, installs) = match outcome {
                    Outcome::Break { iter, installs } => {
                        let total = body.installs.checked_mul(iter)?.checked_add(installs)?;
                        (iter + 1, total)
                    }
                    _ => (len, body.installs.checked_mul(len)?),
                };
                let slot = match finish {
                    Finish::Loop(_) | Finish::Map(..) => 0,
                    _ => body.result?,
                };
                let value = |i: usize| {
                    let kind = body.plan.nodes[body.plan.outputs[i]].kind;
                    kind.unpack(args.state[i]).expand()
                };
                if let Some(h) = body.handler {
                    let sent = usize::try_from(args.state[h.count]).ok()?;
                    self.ssa_commit(h.key, sent, installs, h.value.map(|i| args.state[i]))?;
                    self.report.ssa_requests += sent;
                } else {
                    self.serial = self.serial.checked_add(installs)?;
                }
                match finish {
                    Finish::Loop(exit) => {
                        for &(offset, cell) in &body.cells {
                            self.regs[self.base + offset] = value(cell);
                        }
                        for (array, buffer) in body.arrays.iter().zip(args.memory) {
                            buffer.publish(array, &mut self.regs[self.base + array.offset]);
                        }
                        self.pc = exit;
                    }
                    Finish::Fold(acc, exit) => {
                        self.regs[self.base + acc as usize] = if body.tuple_width == 0 {
                            value(slot)
                        } else {
                            V::components((0..body.tuple_width).map(value).collect())
                        };
                        self.pc = exit;
                    }
                    Finish::Map(acc, exit) => {
                        self.regs[self.base + acc as usize] = output.finish();
                        self.pc = exit;
                    }
                    Finish::Return => {
                        if let Err(err) = self.exit_with(Exit::Caller, value(slot)) {
                            return Some(Err(err));
                        }
                    }
                }
                steps
            }
            Outcome::Stopped {
                iter,
                count,
                value,
                installs,
            } => {
                let h = body.handler?;
                let resumed = usize::try_from(count).ok()?;
                let total = iter.checked_mul(body.installs)?.checked_add(installs)?;
                let answer = match body.stop? {
                    Answer::Unit => V::Unit,
                    Answer::Scalar(kind) => kind.unpack(value).expand(),
                };
                match self.ssa_stop(h.key, resumed, total, answer, |_| {}) {
                    Ok(true) => (),
                    Ok(false) => return None,
                    Err(err) => return Some(Err(err)),
                }
                self.report.ssa_stops += 1;
                self.report.ssa_requests += resumed + 1;
                iter + 1
            }
        };
        self.completed(&body, outcome, len, steps, native);
        Some(Ok(()))
    }
}
