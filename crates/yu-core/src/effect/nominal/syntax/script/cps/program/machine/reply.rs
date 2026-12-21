//! A request during h (k e) can suspend e before delivering its answer.
//! Charge the still waiting replies, never the completed iterations.
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn interrupted(&self, start: usize) -> Run<usize> {
        let Some(V::Closure(id, job)) = self.regs.get(start) else {
            return Ok(0);
        };
        if !matches!(self.p.functions[*id as usize].depth, Depth::Reply) {
            return Ok(0);
        }
        let waiting = job
            .captures
            .iter()
            .filter_map(|x| match x {
                V::Resume(k) => Some(k.interrupted + 1),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        // The active reply already contributes one through its return.
        if waiting.saturating_sub(1) > self.depth - self.used {
            return Err(RuntimeError::Depth);
        }
        Ok(waiting)
    }
}

impl Drop for Packet {
    fn drop(&mut self) {
        if self.interrupted == 0 {
            return;
        }
        // A chain of interrupted replies is a chain of owned closures.
        // At the depth limit release it iteratively. Shared ancestors
        // belong to another shot and remain intact.
        let mut pending = std::mem::take(&mut self.regs);
        while let Some(value) = pending.pop() {
            match value {
                V::Closure(_, f) => {
                    if let Ok(f) = Rc::try_unwrap(f) {
                        pending.extend(f.captures);
                    }
                }
                V::Resume(k) | V::Suspended(_, k) | V::ShotList(k) => {
                    if let Ok(mut k) = Rc::try_unwrap(k) {
                        k.interrupted = 0;
                        pending.extend(k.regs.drain(..));
                    }
                }
                V::Crossed(pair, _) => {
                    if let Ok((_, inner)) = Rc::try_unwrap(pair) {
                        pending.push(inner);
                    }
                }
                _ => (),
            }
        }
    }
}
