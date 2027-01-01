//! CutObservers.Separation. After structural alignment the two passes
//! can share a value solve if the same choices are forced on both.
use super::*;

const READ: u8 = 1;
const DIRTY: u8 = 2;
const OPERATOR: u8 = 4;

// Multi-source closure on the existing supplier table. Mark on
// discovery so even heavily shared suppliers occupy one stack slot.
fn closure(
    g: &Graph,
    marks: &mut [u8],
    stack: &mut Vec<Id>,
    roots: impl Iterator<Item = Id>,
    bit: u8,
    stop: impl Fn(Id, u8) -> bool,
) -> bool {
    let mut push = |stack: &mut Vec<Id>, i: Id| {
        if marks[i] & bit == 0 {
            if stop(i, marks[i]) {
                return false;
            }
            marks[i] |= bit;
            stack.push(i);
        }
        true
    };
    for i in roots {
        if !push(stack, i) {
            return false;
        }
    }
    while let Some(i) = stack.pop() {
        for &j in &g.before[i] {
            if !push(stack, j) {
                return false;
            }
        }
    }
    true
}

impl Graph {
    pub(super) fn separated(&self, origin: &CutOrigin<'_>) -> Option<Vec<bool>> {
        let base = origin.base();
        // SignedCut.heads, no_extra. Display tests see the same
        // constructors. A leaf has no latent arrow to grant, so the
        // same pure rows are checked. Neither test may be skipped.
        // Without product inputs the width pass must be idle (caller)
        // and no shared slot may distinguish the new leaf classes.
        if self.defaults.is_empty()
            || base.template.is_some()
            || self.has_top
            || self.role_slots.is_some()
            || !self.rigid.is_empty()
            || !self.quantified.is_empty()
            || !self.local_rows.is_empty()
            || (self.product_inputs.is_empty() && !self.shared.values.is_empty())
            || self.containers.values().any(|k| k.numeric())
            || self
                .elements
                .iter()
                .any(|(source, key, _)| key.as_ref().is_some_and(|s| self.can_select(*source, s)))
            || self
                .operators
                .iter()
                .any(|&(i, _, op)| op == Arithmetic::Eq && !self.leaf(i))
        {
            return None;
        }
        let mut targets = vec![false; self.ports.len()];
        for d in &self.defaults {
            if d.thunk || d.missing.is_some() || !self.leaf(d.from) || !self.leaf(d.to) {
                return None;
            }
            if d.from != d.to {
                if !base.before[d.to].is_empty() {
                    return None;
                }
                targets[d.to] = true;
            }
        }
        if matches!(origin, CutOrigin::Saved(_)) && base.operators.iter().any(|&(i, ..)| targets[i])
        {
            return None;
        }
        if self.elements.is_empty() && self.operators.is_empty() && self.comparisons.is_empty() {
            return Some(targets);
        }

        // Lower evidence, liveness and division gates all read these
        // cones. Comparison operands only produce new caps. A range
        // iteration can raise the item's floor, never link it.
        let mut marks = vec![0; self.ports.len()];
        let mut stack = Vec::new();
        let roots = self
            .operators
            .iter()
            .flat_map(|&(x, y, _)| [x, y])
            .chain(self.comparisons.iter().flat_map(|&(x, y, _)| [x, y]))
            .chain(self.elements.iter().map(|e| e.0));
        if !closure(self, &mut marks, &mut stack, roots, READ, |i, _| targets[i]) {
            return None;
        }
        if !self.operators.is_empty() {
            // Support.solve_eq. Future demands and both endpoints of
            // every future link are already marked. Extend this same
            // closure with the written caps. If it misses all targets,
            // even a raw mask follows exactly the original schedule.
            let seeds = self
                .capped_ports()
                .filter_map(|(i, p)| p.upper.is_some().then_some(i));
            if closure(self, &mut marks, &mut stack, seeds, READ, |i, _| targets[i]) {
                return Some(targets);
            }
            stack.clear();
            // Only a role can inspect a propagated cap or add new
            // supplier edges. Protect both ends, including outputs
            // that can later be equated by group_operators.
            for &(a, b, _) in &self.operators {
                marks[a] |= OPERATOR;
                marks[b] |= OPERATOR;
            }
            let sources = self
                .defaults
                .iter()
                .filter(|d| d.from != d.to)
                .map(|d| d.from);
            if !closure(self, &mut marks, &mut stack, sources, DIRTY, |_, m| {
                m & OPERATOR != 0
            }) || self
                .capped_ports()
                .any(|(_, p)| p.upper.is_some_and(|u| u.scalars != u.scalars.canonical()))
            {
                return None;
            }
        }
        Some(targets)
    }
}
