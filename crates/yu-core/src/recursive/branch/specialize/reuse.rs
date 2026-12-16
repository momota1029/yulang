//! Reuse a body only after interval solving and numeric specialization.
//! A matching signature alone cannot distinguish a new literal, a new
//! capture or a relocated call. See Incremental.Code.image_exact.
use super::super::Signature;
use super::{Body, Function, I, Profile};
use std::sync::Arc;

#[derive(Default)]
pub(crate) struct Cache {
    #[cfg(feature = "syntax")]
    pub try_straight: bool,
    #[cfg(feature = "syntax")]
    pub(super) straight: Vec<Arc<Body>>,
    #[cfg(feature = "syntax")]
    pub(super) addresses: Arc<[super::super::relocation::Address]>,
    #[cfg(feature = "syntax")]
    pub shared_cells: usize,
    #[cfg(feature = "syntax")]
    pub shifted_cells: usize,
    pub(super) entries: Vec<Option<Saved>>,
    pub generated: usize,
    pub reused: usize,
}

pub(super) struct Saved {
    pub key: Key,
    pub body: Arc<Body>,
}

#[derive(PartialEq, Eq)]
pub(super) struct Key {
    initializer: bool,
    signature: Signature,
    invocations: usize,
    dependencies: Vec<(usize, Signature)>,
}

impl Key {
    pub(super) fn read(
        i: usize,
        public: usize,
        signatures: &[Profile],
        row: &Function,
        invocations: usize,
        code: &[I],
    ) -> Option<Self> {
        let signature = signatures[i].scalar()?;
        // Captures also have an inference-only call to public + slot
        // (Frame::import). Check these in addition to the real calls.
        // A shared range summary, layout, action or post-pruning body
        // depends on more than the scalar signatures.
        if code.iter().any(|op| {
            matches!(
                op,
                I::Action(_) | I::Make { .. } | I::Dispatch { .. } | I::CapturedIndex(_) | I::Stop
            )
        }) {
            return None;
        }
        let mut dependencies = Vec::with_capacity(row.calls.len());
        for c in &row.calls {
            dependencies.push((c.target, signatures.get(c.target)?.scalar()?));
        }
        Some(Self {
            initializer: i >= public,
            signature,
            invocations,
            dependencies,
        })
    }
}

impl Cache {
    #[cfg(feature = "syntax")]
    pub(crate) fn is_straight(&self) -> bool {
        !self.straight.is_empty()
    }

    pub(super) fn get(&self, i: usize, key: &Key, code: &[I]) -> Option<&Arc<Body>> {
        let old = self.entries.get(i)?.as_ref()?;
        let previous = &old.body.code;
        (&old.key == key
            && code.len() == previous.len()
            && code.iter().zip(previous).all(|(a, b)| same(a, b)))
        .then_some(&old.body)
    }
}

// The operands of Invoke are local indices into the ordered call table.
// Only identical instructions can share a table. Compare float bits too.
fn same(a: &I, b: &I) -> bool {
    match (a, b) {
        (I::Push(x), I::Push(y)) => x == y,
        (I::Load(x), I::Load(y))
        | (I::Capture(x), I::Capture(y))
        | (I::Invoke(x), I::Invoke(y))
        | (I::Jump(x), I::Jump(y))
        | (I::JumpUnless(x), I::JumpUnless(y)) => x == y,
        (I::Op(x), I::Op(y)) => x == y,
        (I::Cast(x), I::Cast(y)) => x == y,
        (I::Index(x), I::Index(y)) => x == y,
        (I::Format(x), I::Format(y)) => x == y,
        (I::Display, I::Display) | (I::Return, I::Return) => true,
        _ => false,
    }
}
