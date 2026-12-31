//! Native.Projections: each row records a pure read, never the result
//! of calling the user's function. A prefix is enough for an early cut.
use super::*;

mod branch;
use branch::Branch;
use std::rc::Weak as WeakRc;

// Retain the allocation identity, including its layout. A root or
// child can outlive the entry, disappear, or detach via Rc::make_mut.
enum Root {
    Variant(WeakRc<(Arc<Tag>, Option<V>)>),
    Node(WeakRc<value::Node<3>>),
    WideNode(WeakRc<value::Node<6>>),
}

impl Root {
    fn of(v: &V) -> Option<Self> {
        Some(match v {
            V::Variant(x, false) => Self::Variant(Rc::downgrade(x)),
            V::Node(x) => Self::Node(Rc::downgrade(x)),
            V::WideNode(x) => Self::WideNode(Rc::downgrade(x)),
            _ => return None,
        })
    }

    fn shared(v: &V) -> bool {
        match v {
            V::Variant(x, false) => Rc::strong_count(x) > 1,
            V::Node(x) => Rc::strong_count(x) > 1,
            V::WideNode(x) => Rc::strong_count(x) > 1,
            _ => false,
        }
    }

    fn same(&self, v: &V) -> bool {
        match (self, v) {
            (Self::Variant(w), V::Variant(x, false)) => w.as_ptr() == Rc::as_ptr(x),
            (Self::Node(w), V::Node(x)) => w.as_ptr() == Rc::as_ptr(x),
            (Self::WideNode(w), V::WideNode(x)) => w.as_ptr() == Rc::as_ptr(x),
            _ => false,
        }
    }
}

const LIMIT: usize = 1 << 14;

// Per Machine, up to four hot root/template pairs and 256 KiB each.
// Weak ownership prevents address reuse without retaining a tree or
// interfering with unique destruction. Rc::make_mut detaches a weak root.
pub(in super::super) struct Trace {
    root: Root,
    branch: Option<Branch>,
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
        let Cell::Data(root) = input else {
            return None;
        };
        let pos = cache
            .iter()
            .position(|t| t.root.same(root) && t.plan.as_ptr() == Arc::as_ptr(plan));
        let pos = pos.or_else(|| {
            cache.iter_mut().position(|t| {
                t.plan.as_ptr() == Arc::as_ptr(plan)
                    && !t.disabled
                    && t.branch
                        .as_ref()
                        .is_some_and(|b| b.refresh(root, &mut t.rows))
            })
        });
        if let Some(i) = pos {
            if !cache[i].root.same(root) {
                cache[i].root = Root::of(root)?;
            }
            cache[..=i].rotate_right(1);
        } else {
            // A moved root can still contain shared children.
            let branch = Branch::shared(root);
            if !Root::shared(root) && branch.is_none() {
                return None;
            }
            cache.truncate(3);
            cache.insert(
                0,
                Self {
                    root: Root::of(root)?,
                    branch,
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
        // A replaceable first row must unpack the complete root.
        // No suffix read may use this root or its tuple. The header
        // preserves the distinction for replay at the same site.
        let owner = id & !reader::PAYLOAD;
        if let Some(branch) = &self.branch {
            let valid = if self.rows.is_empty() {
                id == self.root_id && branch.covers(row, self.root_id)
            } else {
                owner != self.root_id
            };
            if !valid {
                self.branch = None;
            }
        }
        let needed = self.rows.len() + row.len();
        if (owner < self.inputs && owner != self.root_id) || needed > LIMIT {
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

#[test]
fn editing_a_unique_root_detaches_its_cached_identity() {
    let tag = super::super::tests::link_tag();
    let fields = || smallvec::smallvec![V::Small(1), V::Unit];
    for mut root in [
        V::Variant(Rc::new((tag.clone(), Some(V::tag_tuple(fields())))), false),
        V::tagged_fields(tag.clone(), fields()),
        V::tagged_fields(
            tag.clone(),
            smallvec::smallvec![V::Small(1), V::Unit, V::Unit, V::Unit],
        ),
    ] {
        let handle = Root::of(&root).unwrap();
        assert!(handle.same(&root));
        assert!(!Root::shared(&root));
        root.edit_fields().unwrap().1[0] = V::Small(2);
        assert!(!handle.same(&root));
    }
}
