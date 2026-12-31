//! Keep the per-VM admission limit. The first encounter of a kernel
//! in this VM can inherit both heat and code from another on this thread.
use super::*;
use std::cell::{Cell, OnceCell, RefCell};

#[derive(Default)]
pub(in super::super) struct Cache(Vec<Rc<Entry>>);

const CAPACITY: usize = 8;
const THRESHOLD: usize = 32_768;

struct Entry {
    code: Kernel,
    slices: [bool; 2],
    pending: Cell<usize>,
    compiled: OnceCell<Option<Executable>>,
}

impl Cache {
    pub(in super::super) fn get(&mut self, code: &Kernel, grid: &Grid) -> Option<&Executable> {
        let slices = [
            matches!(grid.rows, Axis::Values(_)),
            matches!(grid.cols, Axis::Values(_)),
        ];
        let n = grid.height.checked_mul(grid.width)?;
        let entry = if let Some(i) = self.0.iter().position(|e| e.matches(code, slices)) {
            &self.0[i]
        } else {
            // Pin each of the first few kernels until this VM exits.
            // Cycling through more shapes cannot trigger recompilation.
            if self.0.len() == CAPACITY {
                return None;
            }
            self.0.push(Entry::recent(code, slices)?);
            self.0.last()?
        };
        if entry.pending.get() != 0 {
            let remaining = entry.pending.get().saturating_sub(n);
            entry.pending.set(remaining);
            if remaining != 0 {
                return None;
            }
        }
        // Build outside the table borrow. A failed build also consumes
        // this entry's attempt, as in the VM-local cache.
        entry
            .compiled
            .get_or_init(|| Executable::new(code, slices))
            .as_ref()
    }
}

thread_local! {
    static RECENT: RefCell<Vec<Rc<Entry>>> = const { RefCell::new(Vec::new()) };
}

impl Entry {
    // These are exactly the inputs to Executable::new. Axis lengths,
    // pointers, seeds and captures are arguments of Executable::run.
    fn matches(&self, code: &Kernel, slices: [bool; 2]) -> bool {
        self.slices == slices && self.code == *code
    }

    fn recent(code: &Kernel, slices: [bool; 2]) -> Option<Rc<Self>> {
        RECENT
            .try_with(|table| {
                let mut entries = table.try_borrow_mut().ok()?;
                if let Some(i) = entries.iter().position(|e| e.matches(code, slices)) {
                    entries[..=i].rotate_right(1);
                } else {
                    if entries.len() == CAPACITY {
                        entries.pop();
                    }
                    entries.insert(
                        0,
                        Rc::new(Self {
                            code: code.clone(),
                            slices,
                            pending: Cell::new(THRESHOLD),
                            compiled: OnceCell::new(),
                        }),
                    );
                }
                Some(Rc::clone(&entries[0]))
            })
            .ok()
            .flatten()
    }
}

#[cfg(test)]
mod tests;
