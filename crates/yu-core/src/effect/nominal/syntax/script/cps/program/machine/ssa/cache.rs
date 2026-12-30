//! A Step has fixed operands and exits within one immutable Program.
//! Several handler tables or cell layouts can reach that same Step.
//! Only successful conversions are retained. Contention is a miss.
use super::*;
use std::sync::Mutex;

const CAPACITY: usize = 8;

#[derive(Default)]
pub(in super::super::super) struct PlanCache(Mutex<Vec<Arc<Template>>>);

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn ssa_plan(&mut self, item: u32, exit: usize) -> Option<(Arc<Template>, Bindings)> {
        if let Ok(mut plans) = self.p.ssa.0.try_lock() {
            for i in 0..plans.len() {
                let body = &plans[i];
                if body.pc == self.pc
                    && let Some(args) = body.rebind(self)
                {
                    let body = Arc::clone(body);
                    plans[..=i].rotate_right(1);
                    self.report.ssa_plan_hits += 1;
                    return Some((body, args));
                }
            }
        }
        let (body, args) = lower::build(self, item, exit)?;
        let body = Arc::new(body);
        if let Ok(mut plans) = self.p.ssa.0.try_lock() {
            plans.truncate(CAPACITY - 1);
            plans.insert(0, Arc::clone(&body));
        }
        self.report.ssa_plan_builds += 1;
        Some((body, args))
    }
}

impl Template {
    fn rebind<const T: bool>(&self, m: &Machine<'_, T>) -> Option<Bindings> {
        // A fresh state also resets the number of resumed requests to zero.
        let mut args = Bindings::default();
        args.state.resize(self.plan.outputs.len(), 0);
        if let Some(h) = self.handler {
            args.state[h.value] = m.ssa_seed(h.key, h.table)?;
        }
        // Recheck every distinct reference, including aliases. This keeps
        // both the version partition and the disjointness from local reads.
        for &(i, offset) in &self.references {
            if m.cell(Src::Local(i)).ok()? != m.base.checked_add(offset)? {
                return None;
            }
        }
        for &(offset, slot) in &self.cells {
            let word = Word::number(m.regs.get(m.base.checked_add(offset)?)?)?;
            let (kind, bits) = Kind::pack(word)?;
            if kind != self.plan.nodes[self.plan.outputs[slot]].kind {
                return None;
            }
            args.state[slot] = bits;
        }
        for &(src, expected) in &self.inputs {
            let (kind, bits) = Kind::pack(m.number_operand(src)?)?;
            if kind != expected {
                return None;
            }
            args.inputs.push(bits);
        }
        Some(args)
    }
}
