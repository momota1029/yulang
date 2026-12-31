//! A Step fixes the instruction stream, item and exits in one Program.
//! Cache only immutable descriptions. Execution, JIT sites and continuation
//! cursors remain in the VM. See Entry.rebind and Entry.prefer.
use super::*;
use std::sync::Mutex;

const CAPACITY: usize = 8;

#[derive(Default)]
pub(in super::super::super::super) struct RangeCache {
    sites: Mutex<SmallVec<[(usize, Choice); 1]>>,
}

#[derive(Clone)]
enum Choice {
    Whole,
    Local(Arc<Plan>),
}

impl RangeCache {
    fn get(&self, pc: usize) -> Option<Choice> {
        let sites = self.sites.try_lock().ok()?;
        sites.iter().find(|s| s.0 == pc).map(|s| s.1.clone())
    }

    fn remember(&self, pc: usize, choice: Choice) {
        let Ok(mut sites) = self.sites.try_lock() else {
            return;
        };
        if let Some(i) = sites.iter().position(|s| s.0 == pc) {
            sites.remove(i);
        } else if sites.len() == CAPACITY {
            sites.pop();
        }
        sites.insert(0, (pc, choice));
    }
}

impl Plan {
    // All dynamic queries by lower::Builder::input are recorded here.
    // This also declines if a later call needs a different specialization.
    fn accepts<const TRACE: bool>(&self, m: &Machine<'_, TRACE>) -> bool {
        self.table.is_none()
            && self
                .inputs
                .iter()
                .all(|v| m.representation(v.place) == Some(Repr::Word(v.kind)))
            && self
                .vectors
                .iter()
                .all(|v| m.representation(v.place) == Some(Repr::Vector(v.kind)))
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super::super) fn prepared_range(
        &mut self,
        sequence: &V,
        position: u32,
        item: u32,
        exit: usize,
    ) -> Option<Run<()>> {
        if TRACE
            || self.debugging
            || !matches!(
                self.regs.get(self.base + position as usize),
                Some(V::Small(0))
            )
        {
            return None;
        }
        let choice = self.p.ranges.get(self.pc)?;
        if let Choice::Local(plan) = &choice
            && !plan.accepts(self)
        {
            return None;
        }
        Some(self.enter_range(sequence, position, item, exit, Some(choice)))
    }

    pub(in super::super::super) fn local_range(
        &mut self,
        sequence: &V,
        position: u32,
        item: u32,
        exit: usize,
    ) -> Run<()> {
        self.enter_range(sequence, position, item, exit, None)
    }

    fn enter_range(
        &mut self,
        sequence: &V,
        position: u32,
        item: u32,
        exit: usize,
        choice: Option<Choice>,
    ) -> Run<()> {
        let pc = self.pc;
        let pos = self.base + position as usize;
        if !matches!(self.regs.get(pos), Some(V::Small(0))) {
            return Ok(());
        }
        let V::Range(span) = sequence else {
            return Ok(());
        };
        let ordinary = !TRACE && !self.debugging;
        let preferred = matches!(choice, Some(Choice::Whole));
        let try_whole = |m: &mut Self| {
            if !ordinary {
                return None;
            }
            let (Source::Range(start), len) = Source::from(sequence)? else {
                return None;
            };
            let result = m.try_ssa_loop(start, len, item, exit, None)?;
            if !preferred && result.is_ok() {
                m.p.ranges.remember(pc, Choice::Whole);
            }
            Some(result)
        };
        // The hint is only an ordering decision. SSA rechecks the live
        // handler and permissions and may roll back without publishing.
        if preferred && let Some(result) = try_whole(self) {
            return result;
        }
        let Some(mut window) = Window::new(span, 0) else {
            return Ok(());
        };
        let prepared = if let Some(Choice::Local(plan)) = choice {
            Some(plan)
        } else {
            None
        };
        let fresh = prepared.is_none();
        let mut engine = self.lanes.take().unwrap_or_default();
        let runner = engine.local.runner(self, item, exit - 2, prepared);
        // Committing even one local item would prevent SSA from running
        // a closed handler across the send and the remaining suffix.
        let first = preferred
            || ordinary
                && runner.as_ref().is_some_and(|r| match r.request {
                    Request::None => false,
                    Request::Unit(key) => self.direct_response(key),
                    Request::Value => true,
                });
        if first
            && !preferred
            && let Some(result) = try_whole(self)
        {
            self.lanes = Some(engine);
            return result;
        }
        let result = runner.and_then(|r| {
            let progress = self.run_local(r, &mut window)?;
            if ordinary
                && fresh
                && window.reaches_end
                && window.len >= 2
                && progress.0 != 0
                && matches!(r.request, Request::None)
                && r.plan.table.is_none()
            {
                self.p
                    .ranges
                    .remember(pc, Choice::Local(Arc::clone(&r.plan)));
            }
            Some(progress)
        });
        self.lanes = Some(engine);
        if !first
            && result.is_none_or(|(done, _)| done == 0)
            && let Some(outcome) = try_whole(self)
        {
            return outcome;
        }
        if let Some(progress) = result {
            self.finish_local(&window, position, exit, progress, resume::RETRIES);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
