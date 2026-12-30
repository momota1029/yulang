//! Keep only generated code and the inputs to code generation. The VM,
//! its operand buffers and handler chain never enter the cache.
use super::super::Report;
use super::{Function, Plan, compile};
use std::{
    cell::RefCell,
    rc::Rc,
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
    time::Instant,
};

pub(in super::super) const THRESHOLD: usize = 32_768;

// This hint lives as long as the guarded template. It never publishes
// code or values: generated functions remain local to their thread.
#[derive(Default)]
pub(in super::super) struct Heat(AtomicUsize);

impl Heat {
    pub(in super::super) fn record(&self, completed: usize) {
        if completed != 0 {
            self.0.fetch_add(completed, Relaxed);
        }
    }

    pub(in super::super) fn claim(&self) -> bool {
        // Spend the credit even on failure or eviction. A failed
        // compilation must not cause a retry on every short call.
        self.0.load(Relaxed) >= THRESHOLD && self.0.swap(0, Relaxed) >= THRESHOLD
    }
}

pub(in super::super) struct Executable {
    pub(super) function: Function,
    pub(super) plan: Plan,
    pub(super) inputs: usize,
}

const CAPACITY: usize = 8;

thread_local! {
    static RECENT: RefCell<Vec<Rc<Executable>>> = const { RefCell::new(Vec::new()) };
}

impl Executable {
    pub(in super::super) fn lookup(plan: &Plan, inputs: usize) -> Option<Rc<Self>> {
        // A hit pins the module through the call, independently of the
        // table borrow. TLS destruction can only disable reuse.
        RECENT
            .try_with(|recent| {
                let mut entries = recent.try_borrow_mut().ok()?;
                let i = entries
                    .iter()
                    .position(|e| e.inputs == inputs && e.plan == *plan)?;
                entries[..=i].rotate_right(1);
                Some(Rc::clone(&entries[0]))
            })
            .ok()
            .flatten()
    }

    pub(in super::super) fn build(
        plan: &Plan,
        inputs: usize,
        report: &mut Report,
    ) -> Option<Rc<Self>> {
        // Compile outside the borrow. Do not evict working code on failure.
        let start = Instant::now();
        let mut bytes = 0;
        let function = Function::new(|module| {
            let (id, size) = compile(module, plan, inputs)?;
            bytes = size;
            Some(id)
        })?;
        report.ssa_native_build_nanos += start.elapsed().as_nanos();
        report.ssa_native_builds += 1;
        report.ssa_native_code_bytes += bytes;
        let code = Rc::new(Self {
            function,
            plan: plan.clone(),
            inputs,
        });
        let _ = RECENT.try_with(|recent| {
            if let Ok(mut entries) = recent.try_borrow_mut() {
                entries.truncate(CAPACITY - 1);
                entries.insert(0, Rc::clone(&code));
            }
        });
        Some(code)
    }
}
