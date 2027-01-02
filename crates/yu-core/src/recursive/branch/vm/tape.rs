//! Keep one checked control tape for every entry, including resumed PCs.
//! Only the selection pass is local to a block. Validation, handler plans
//! and recognition of reductions have already inspected the whole tape.
use super::{Program, Step, lists};
use std::cell::{Cell, Ref, RefCell};

pub(crate) struct Tape {
    steps: RefCell<Vec<Step>>,
    ready: Box<[Cell<bool>]>,
}

const WIDTH: usize = 64;

impl Tape {
    pub(crate) fn fixed(steps: Vec<Step>) -> Self {
        Self {
            steps: RefCell::new(steps),
            ready: Box::default(),
        }
    }

    pub(crate) fn prepare(
        code: &Program,
        mut steps: Vec<Step>,
        private: impl Fn(usize) -> bool,
    ) -> Self {
        // Keep short scripts in one piece, especially wide parallel selections.
        if steps.len() <= WIDTH * 16 || code.relocation.is_some() {
            code.group_selections(&mut steps, private);
            return Self::fixed(steps);
        }
        let blocks = steps.len().div_ceil(WIDTH);
        Self {
            steps: RefCell::new(steps),
            ready: vec![Cell::new(false); blocks].into(),
        }
    }

    pub(crate) fn read(&self) -> Ref<'_, [Step]> {
        Ref::map(self.steps.borrow(), Vec::as_slice)
    }

    // The editor replaces Texts and the test runner retargets Jumps.
    // Neither instruction can be rewritten or consumed by a selection.
    pub(crate) fn get_mut(&mut self) -> &mut [Step] {
        self.steps.get_mut()
    }

    pub(super) fn pending(&self, pc: usize) -> bool {
        self.ready.get(pc / WIDTH).is_some_and(|b| !b.get())
    }

    // Drop the running session's read guard before entering here. An
    // enclosing run can still hold a read guard during a writer callback.
    // In that case keep executing checked, ungrouped instructions.
    #[cold]
    pub(super) fn prepare_block(
        &self,
        code: &Program,
        pc: usize,
        private: &impl Fn(usize) -> bool,
    ) -> bool {
        let Ok(mut steps) = self.steps.try_borrow_mut() else {
            return false;
        };
        // Preserve even a wide batch entered in the middle. Expand across
        // a boundary only if two adjacent destinations might be grouped.
        // Each successful expansion consumes another whole block, once.
        let mut first = pc / WIDTH;
        let mut past = first + 1;
        let joins = |boundary: usize| {
            let at = boundary * WIDTH;
            match (&steps[at - 1], &steps[at]) {
                (Step::Eval(a), Step::Eval(b)) => a.checked_add(1) == Some(*b),
                (Step::List(a), Step::List(b)) => {
                    a.to.checked_add(1) == Some(b.to)
                        && matches!(a.op, lists::Op::Select { .. })
                        && matches!(b.op, lists::Op::Select { .. })
                }
                _ => false,
            }
        };
        while first > 0 && !self.ready[first - 1].get() && joins(first) {
            first -= 1;
        }
        while past < self.ready.len() && !self.ready[past].get() && joins(past) {
            past += 1;
        }
        let end = steps.len().min(past * WIDTH);
        code.group_selections(&mut steps[first * WIDTH..end], private);
        for block in &self.ready[first..past] {
            block.set(true);
        }
        true
    }
}
