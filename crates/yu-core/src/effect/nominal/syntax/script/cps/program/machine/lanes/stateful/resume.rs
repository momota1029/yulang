//! Only a normal Leave of the pending iteration may advance its cursor.
//! There is no per-Step probe, and no machine-global pending continuation.
use super::*;

// Cross short bursts without rebinding on every item of a dense stream.
// A successful batch renews the budget independently in each branch.
pub(super) const RETRIES: u8 = 8;
const MIN_SUFFIX: usize = 8;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn finish_local(
        &mut self,
        window: &Window,
        position: u32,
        exit: usize,
        (done, inner): (usize, usize),
        retries: u8,
    ) {
        if TRACE {
            let calls = window.slots[PRIMITIVES as usize] as usize;
            self.report.calls += calls;
            self.report.primitives += calls;
        }
        self.report.local_steps += done + inner;
        if window.offset != 0 {
            self.report.resumed_steps += done + inner;
        }
        self.serial += done + inner;
        if done == window.len && window.reaches_end {
            self.pc = exit;
            return;
        }
        if TRACE {
            self.report.local_stops += 1;
        }
        self.regs[self.base + position as usize] = V::Small((window.offset + done) as i64);

        // Fuse exactly Step; Enter for the first uncommitted item. It is
        // still in the checked window. Leave short tails to dispatch.
        let retries = if done != 0 { RETRIES } else { retries };
        if !TRACE
            && !self.debugging
            && window.len - done > MIN_SUFFIX
            && retries != 0
            && let Instr::Enter(table, width) = self.p.code[self.pc + 1]
            && position.checked_add(2) == Some(width)
        {
            self.write(position + 1, V::Small(window.first + done as i64));
            self.install(table, width, retries);
            self.pc += 2;
        }
    }

    pub(in super::super::super) fn resume_local(&mut self, retries: u8) {
        // A packet can move to a different frame or run more than once.
        // Recognize the actual back edge and bind only the current values.
        let [
            Instr::Binary(pos, Arithmetic::Add, Src::Local(src), Src::Small(1)),
            Instr::Jump(step),
        ] = self.p.code[self.pc..self.pc + 2]
        else {
            return;
        };
        let Instr::Step(item, seq, Src::Local(index), exit) = self.p.code[step] else {
            return;
        };
        if pos != src
            || pos != index
            || pos.checked_add(1) != Some(item)
            || self.pc.checked_add(2) != Some(exit)
            || self.used > self.depth
            || self.calls.last().is_some_and(|r| r.root == SCALAR)
        {
            return;
        }
        let Some(&V::Small(i)) = self.regs.get(self.base + pos as usize) else {
            return;
        };
        let Some(offset) = i.checked_add(1).and_then(|n| usize::try_from(n).ok()) else {
            return;
        };
        let Ok(V::Range(span)) = self.read(seq) else {
            return;
        };
        let Some(mut window) = Window::new(&span, offset) else {
            return;
        };
        if self.local_loops.sites.is_empty() {
            return;
        }
        let mut cache = std::mem::take(&mut self.local_loops);
        // Execute the increment and jump even if rebinding then fails.
        // A miss continues at Step, never at Bounds or at the old Send.
        self.write(pos, V::Small(offset as i64));
        self.pc = step;
        let result = cache
            .sites
            .iter_mut()
            .find(|(pc, _)| *pc == step)
            .and_then(|(_, r)| r.as_mut())
            // Repacking a whole table at every side exit could be quadratic.
            .filter(|r| r.plan.table.is_none())
            .and_then(|r| self.run_local(r, &mut window));
        self.local_loops = cache;
        if let Some(progress) = result {
            self.finish_local(&window, pos, exit, progress, retries);
        }
    }
}
