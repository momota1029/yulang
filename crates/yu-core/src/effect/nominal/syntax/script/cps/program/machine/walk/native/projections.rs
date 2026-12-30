//! Native.Projections: each row records a pure read, never the result
//! of calling the user's function. A prefix is enough for an early cut.
use super::*;

const LIMIT: usize = 1 << 14;

// Per Machine, up to four hot root/template pairs and 256 KiB each.
// Weak ownership prevents address reuse without retaining a tree or
// interfering with unique destruction. Rc::make_mut detaches a weak root.
pub(in super::super) struct Trace {
    root: std::rc::Weak<(Arc<Tag>, Option<V>)>,
    plan: Weak<Template>,
    root_id: usize,
    inputs: usize,
    disabled: bool,
    pub(super) rows: Vec<Slot>,
}

impl Trace {
    pub(super) fn select<'a>(
        cache: &'a mut Vec<Self>,
        plan: &Arc<Template>,
        input: Cell<'_>,
    ) -> Option<&'a mut Self> {
        let Cell::Data(V::Variant(root, false)) = input else {
            return None;
        };
        let pos = cache.iter().position(|t| {
            t.root.as_ptr() == Rc::as_ptr(root) && t.plan.as_ptr() == Arc::as_ptr(plan)
        });
        if let Some(i) = pos {
            cache[..=i].rotate_right(1);
        } else {
            // A moved, unique tree will not be passed again.
            if Rc::strong_count(root) == 1 {
                return None;
            }
            cache.truncate(3);
            cache.insert(
                0,
                Self {
                    root: Rc::downgrade(root),
                    plan: Arc::downgrade(plan),
                    root_id: 0,
                    inputs: 0,
                    disabled: false,
                    rows: Vec::new(),
                },
            );
        }
        (!cache[0].disabled).then(|| &mut cache[0])
    }

    pub(super) fn prepare(&mut self, root_id: usize, inputs: usize) {
        // Input data words precede every derived handle. Replaying a
        // different partition could mistake an argument for a descendant.
        if self.root_id != root_id || self.inputs != inputs {
            self.rows.clear();
            self.root_id = root_id;
            self.inputs = inputs;
        }
    }

    pub(super) fn record(&mut self, id: usize, row: &[Slot]) {
        // Only the root and handles issued by earlier reads are stable.
        // Reading a capture or another argument invalidates this sequence.
        if self.disabled {
            return;
        }
        let needed = self.rows.len() + row.len();
        if (id < self.inputs && id != self.root_id) || needed > LIMIT {
            self.disabled = true;
            self.rows = Vec::new();
        } else {
            // Geometric growth from an odd first row could exceed LIMIT.
            if needed > self.rows.capacity() {
                self.rows
                    .reserve_exact(needed.next_power_of_two().max(64) - self.rows.len());
            }
            self.rows.extend_from_slice(row);
        }
    }
}
