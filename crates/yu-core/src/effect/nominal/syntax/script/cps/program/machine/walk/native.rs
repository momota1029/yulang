//! Compile the same guarded traversal into forward branches and an
//! explicit stack of return labels. A kernel only sees private buffers.
//! The owner in walk.rs retains sole authority to publish or unwind.
use super::super::lanes::native::{Function, emit};
use super::*;
use cranelift_codegen::ir::{
    Block, InstBuilder, MemFlagsData, Value as Reg, condcodes::IntCC, types::I64,
};
use cranelift_frontend::FunctionBuilder;
use std::{
    cell::RefCell,
    sync::{
        Weak,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
    time::Instant,
};

mod arithmetic;
mod cases;
use cases::Alternative;
mod code;
mod memory;
mod projections;
mod reader;
use memory::Slot;
pub(super) use projections::Trace;

const INT: i64 = 1;
const BIT: i64 = 2;
const FLOAT: i64 = 3;
const UNIT: i64 = 4;
const DATA: i64 = 5;

#[derive(Clone, Copy)]
struct Pair {
    tag: Reg,
    bits: Reg,
}

// Credit only completed portable walks. A single short walk must
// never pay for code generation. Failed builds also spend the credit.
const THRESHOLD: usize = 1 << 16;
const FRAME_LIMIT: usize = 32;

impl Template {
    pub(super) fn record_portable(&self, steps: usize, slots: usize) {
        // The interpreter grows its window array but never shrinks it.
        // Its final length gives the peak without inspecting the tree
        // or adding a check to every descent.
        if slots <= self.width * FRAME_LIMIT {
            self.heat.record(steps);
        }
    }
}

#[derive(Default)]
pub(super) struct Heat(AtomicUsize);

impl Heat {
    pub(super) fn record(&self, steps: usize) {
        self.0.fetch_add(steps, Relaxed);
    }

    fn claim(&self, current: usize) -> bool {
        // Prior runs justify compiling for repeated use. During a single
        // run, require sustained work before spending a millisecond on
        // code generation. Including other walks is conservative.
        let threshold = THRESHOLD.saturating_add(current).min(1 << 19);
        self.0.load(Relaxed) >= threshold && self.0.swap(0, Relaxed) >= threshold
    }
}

// Weak identity prevents address reuse without retaining walk inputs
// or the program. A module must be called and freed on its own thread.
struct Kernel {
    owner: Weak<Template>,
    function: Function,
    frames: usize,
    fixed: usize,
    arms: Vec<Vec<Alternative>>,
}

thread_local! {
    static RECENT: RefCell<Vec<Rc<Kernel>>> = const { RefCell::new(Vec::new()) };
}

fn kernel(t: &Arc<Template>, fixed: usize, report: &mut WalkNative) -> Option<Rc<Kernel>> {
    if let Some(k) = RECENT
        .try_with(|recent| {
            let mut recent = recent.try_borrow_mut().ok()?;
            let i = recent
                .iter()
                .position(|k| k.owner.as_ptr() == Arc::as_ptr(t))?;
            recent[..=i].rotate_right(1);
            Some(Rc::clone(&recent[0]))
        })
        .ok()
        .flatten()
    {
        return Some(k);
    }
    if !t.heat.claim(report.interpreted) {
        return None;
    }
    let start = Instant::now();
    let mut bytes = 0;
    let mut arms = vec![Vec::new(); t.code.len()];
    let function = Function::new(|module| {
        let (id, size) = code::compile(module, t, fixed, &mut arms)?;
        bytes = size;
        Some(id)
    })?;
    report.builds += 1;
    report.build_nanos += start.elapsed().as_nanos();
    report.code_bytes += bytes;
    let nested = t.code.iter().any(|s| {
        matches!(
            s,
            Step::Descend {
                result: Some(_),
                ..
            }
        )
    });
    let frames = if nested { FRAME_LIMIT } else { 1 };
    let k = Rc::new(Kernel {
        owner: Arc::downgrade(t),
        function,
        frames,
        fixed,
        arms,
    });
    let _ = RECENT.try_with(|recent| {
        if let Ok(mut recent) = recent.try_borrow_mut() {
            recent.truncate(7);
            recent.insert(0, Rc::clone(&k));
        }
    });
    Some(k)
}

pub(super) fn attempt(
    plan: &Arc<Template>,
    p: &Program,
    remaining: usize,
    inputs: &Inputs<'_>,
    tree: usize,
    projections: &Projections,
    report: &mut WalkNative,
) -> Option<Completed> {
    let k = kernel(plan, inputs.fixed.len(), report)?;
    let mut cache = projections.0.try_borrow_mut().ok()?;
    let trace = Trace::select(&mut cache, plan, *inputs.initial.get(tree)?);
    let Some(done) = k.run(plan, p, remaining, inputs, tree, trace, report) else {
        report.misses += 1;
        return None;
    };
    report.calls += 1;
    report.steps += done.steps;
    report.resumed += done.requests;
    report.cuts += usize::from(!matches!(done.exit, Exit::Return(_)));
    Some(done)
}
