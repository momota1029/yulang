//! Bottom-up hash-consing for immutable interface nodes. Positions in
//! a solved graph are kept verbatim, including correlations across arrows.
//! The weak tables never retain an old scheme or a mutable graph.
use super::*;
use std::sync::Weak;
use stored::flat::RowKey;

#[derive(Default)]
pub(super) struct Pool {
    nodes: HashMap<Shape, Weak<Ty>>,
    roots: HashMap<Shape, Weak<Scheme>>,
}

// Allocation identity is used only below a live canonical parent.
// If a parent expires, its key cannot produce a hit even if a child
// address was recycled. An upgraded parent keeps both children alive.
#[derive(PartialEq, Eq, Hash)]
struct TypeId(usize);

#[derive(PartialEq, Eq, Hash)]
enum Shape {
    Input(Id, Option<Bound>),
    Output(Vec<Id>, Bound),
    Arrow(TypeId, RowKey, TypeId),
}

fn portable(s: &Scheme) -> bool {
    s.stored.is_none()
        && s.higher.is_none()
        && s.constructor_demands.is_none()
        && s.result_requirements.is_none()
        && s.value_record_presence.is_none()
        && s.captures.is_none()
        && s.template.is_none()
        && !s.has_origins
        && s.demands.is_empty()
        && s.error_lifts.is_empty()
        && s.pure_rows.is_empty()
        && s.callback_sources.is_empty()
        && s.fresh_callbacks.is_empty()
        && s.scalar_bindings.is_empty()
        && s.orders.is_empty()
        && s.arithmetic.is_empty()
        && s.displays.is_empty()
        && s.elements.is_empty()
}

impl Pool {
    pub(super) fn intern(
        &mut self,
        mut scheme: Scheme,
        stats: &mut InferenceStats,
    ) -> (Arc<Scheme>, bool) {
        if portable(&scheme)
            && let Some(key) = self.shape(&mut scheme.ty, stats)
        {
            if let Some(hit) = self.roots.get(&key).and_then(Weak::upgrade) {
                stats.shared_schemes += 1;
                return (hit, true);
            }
            let s = Arc::new(scheme);
            self.roots.insert(key, Arc::downgrade(&s));
            (s, true)
        } else {
            (Arc::new(scheme), false)
        }
    }

    fn shape(&mut self, ty: &mut Ty, stats: &mut InferenceStats) -> Option<Shape> {
        Some(match ty {
            Ty::Input(id, b) => Shape::Input(*id, *b),
            Ty::Output(ids, b) => Shape::Output(ids.clone(), *b),
            Ty::Arrow(a, row, b) => Shape::Arrow(
                self.child(a, stats)?,
                RowKey::read(row)?,
                self.child(b, stats)?,
            ),
            _ => return None,
        })
    }

    fn child(&mut self, node: &mut Arc<Ty>, stats: &mut InferenceStats) -> Option<TypeId> {
        let key = self.shape(Arc::get_mut(node)?, stats)?;
        if let Some(hit) = self.nodes.get(&key).and_then(Weak::upgrade) {
            *node = hit;
            stats.shared_nodes += 1;
        } else {
            self.nodes.insert(key, Arc::downgrade(node));
        }
        Some(TypeId(Arc::as_ptr(node) as usize))
    }

    pub(super) fn sweep(&mut self) {
        self.nodes.retain(|_, v| v.strong_count() > 0);
        self.roots.retain(|_, v| v.strong_count() > 0);
    }
}
