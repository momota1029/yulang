//! PrivateStructuralCut.expanded_one_relay and Demand.fuse_iff.
//! Keep the outer product, occurrence and presence constraints. Only
//! eliminate comparisons on fresh columns with known incidence.
use super::*;

const NONE: Id = Id::MAX;
const MANY: Id = Id::MAX - 1;

fn record(slot: &mut Id, id: Id) {
    *slot = if *slot == NONE { id } else { MANY };
}

#[derive(Clone, Copy)]
struct Links {
    prev: Id,
    next: Id,
    // NONE for a free occurrence, MANY for an external observation.
    // A unique original product owner can supply a terminal demand.
    owner: Id,
    private: bool,
    flat: Option<bool>,
}

impl Links {
    const EMPTY: Self = Self {
        prev: NONE,
        next: NONE,
        owner: NONE,
        private: false,
        flat: None,
    };
}

// Physical indices still refer to the skeleton. Charge even columns
// with no physical index to the original wave's finite-tree limit.
#[derive(Default)]
pub(in super::super) struct Expansion {
    pub(in super::super) ports: ExpandedPorts,
    omitted: usize,
    group: Vec<Id>,
    models: Vec<Id>,
}

impl Expansion {
    pub(in super::super) fn charged(&self) -> usize {
        self.ports.len() + self.omitted
    }

    pub(in super::super) fn new(g: &Graph, shapes: &shape::Classes) -> Self {
        if g.products.is_empty()
            || g.pending.len() < 2
            || !g.read_only_positions()
            || !g.defaults.is_empty()
            || !g.elements.is_empty()
            || !g.product_bounds.is_empty()
            || g.families.is_some()
            || g.selections.is_some()
            // Competing diagnostic sites use breadth-first distance.
            || g.origins.direct_demands.len() > 1
            || !g.pending.iter().any(|&(s, t)| {
                !g.has_product(s) && (!g.has_product(t) || g.opened_products.contains_key(&s)) && shapes.product(s).is_some()
            })
            // With a raw union, a repeated meet can change its spelling
            // even when the denoted set remains the same (UpperDelta).
            || g.capped_ports().any(|(_, p)| p.upper.is_some_and(|b| b.scalars != b.scalars.canonical()))
        {
            return Self::default();
        }
        Self::discover(g, shapes)
    }

    // Only candidate waves need the inline incidence table.
    #[inline(never)]
    fn discover(g: &Graph, shapes: &shape::Classes) -> Self {
        let mut plan = Self::default();
        // Count the pending multigraph conservatively. Repeated edges
        // may prevent a cut. A component of a pre-existing constructor
        // could still receive edges from its parent's decomposition.
        let mut links = smallvec::SmallVec::<[Links; 64]>::from_elem(Links::EMPTY, shapes.len());
        for &(s, t) in &g.pending {
            record(&mut links[s].next, t);
            record(&mut links[t].prev, s);
        }
        // A direct call has no arrow to decompose in this walk.
        for child in g
            .arrows
            .iter()
            .flat_map(|(_, a)| [a.input, a.output])
            .chain(g.ordered_items())
            .chain(g.variants.values().map(|&(_, i)| i))
            .chain(g.members.iter().copied())
            // Reopening a stored slot can introduce a new producer.
            .chain(g.shared.values.values().copied())
            .chain(g.projections.iter().copied())
            .chain(g.positions.iter().flat_map(|p| [p.input, p.result]))
            .chain(g.boundaries.iter().copied())
            .chain(g.before.edges().flat_map(|(s, t)| [s, t]))
            .chain(g.operators.iter().flat_map(|&(a, b, _)| [a, b]))
            .chain(g.dense_ops.iter().flat_map(|&(a, b, c, _)| [a, b, c]))
            .chain(g.quantified.values().flatten().copied())
            .chain(g.rigid.iter().flat_map(|&(a, b)| [a, b]))
        {
            links[child].owner = MANY;
        }
        for site in g.column_sites.iter().chain(&g.reference_centers) {
            for port in site.observed_ports() {
                links[port].owner = MANY;
            }
        }
        // Unresolved result requirements are exported in negative
        // position. Two independent demands must keep distinct IDs.
        if let Some(calls) = &g.result_calls {
            for call in calls.iter() {
                links[call.result].owner = MANY;
            }
        }
        for (&parent, fields) in &g.products {
            for &child in fields.values() {
                record(&mut links[child].owner, parent);
            }
        }
        for id in 0..links.len() {
            let p = &g.ports[id];
            if links[id].owner != NONE
                || !g.free_leaf(id)
                || p.lower != Bound::NEVER
                || p.branch_join()
            {
                continue;
            }
            let root = shapes.representative(id);
            let flat = *links[root].flat.get_or_insert_with(|| {
                shapes.product(id).is_some_and(|fields| {
                    !fields.is_empty() && fields.values().all(|&c| shapes.unstructured(c))
                })
            });
            links[id].private = flat;
        }
        // A link must be the only exit from its source and the only
        // entrance to its target. The chain may start at a merge or end
        // at a fork. An isolated cycle has no start and is left intact.
        let linked = |i: Id, j: Id| {
            i < MANY
                && j < MANY
                && links[i].private
                && links[j].private
                && links[i].next == j
                && links[j].prev == i
        };
        for (start, first) in links.iter().enumerate() {
            if !first.private || linked(first.prev, start) {
                continue;
            }
            let mut end = start;
            while linked(end, links[end].next) {
                end = links[end].next;
            }
            let model = Self::demand(g, shapes, &links, end);
            if end == start && model.is_none() {
                continue;
            }
            if plan.group.is_empty() {
                plan.group.resize(shapes.len(), NONE);
            }
            let mut i = start;
            loop {
                plan.group[i] = plan.models.len();
                if i == end {
                    break;
                }
                i = links[i].next;
            }
            plan.models.push(model.unwrap_or(NONE));
        }
        plan
    }

    // A negative record has a private, pre-existing requirement. Its
    // child may have scalar caps, but no independent producer or later
    // annotation cut. The parent's only supplier must be this chain.
    fn demand(g: &Graph, shapes: &shape::Classes, links: &[Links], end: Id) -> Option<Id> {
        let [opened] = g.opened_products.get(&end)?.as_slice() else {
            return None;
        };
        let demand = opened.demand;
        let pin = links[demand];
        if links[end].next != demand
            || pin.prev != end
            || pin.next != NONE
            || pin.owner != NONE
            || g.provided.contains(&demand)
            || g.optional.contains_key(&demand)
        {
            return None;
        }
        let fields = g.products.get(&demand)?;
        let layout = shapes.product(end)?;
        (!fields.is_empty()
            && fields.keys().all(|key| layout.contains_key(key))
            && fields.values().all(|&child| {
                let p = &g.ports[child];
                links[child].owner == demand
                    && links[child].prev == NONE
                    && p.lower == Bound::NEVER
                    && !p.annotated()
                    && !p.dividing()
                    && !p.branch_join()
                    && !p.list_pin()
                    && !g.quantified.contains_key(&child)
            }))
        .then_some(demand)
    }

    // Expansion need not follow value flow. Install a fresh table at
    // the first visited endpoint, leaving insertion order intact.
    pub(super) fn reuse(&mut self, g: &mut Graph, id: Id, shape: &Product<Id>) -> bool {
        let Some(&group) = self.group.get(id) else {
            return false;
        };
        if group == NONE {
            return false;
        }
        let model = &mut self.models[group];
        if *model == NONE {
            *model = id;
            return false;
        }
        let fields = g.products[model].clone();
        let width = fields.len();
        self.omitted += width;
        if width == shape.len() {
            g.omit_columns(width);
            g.insert_product(id, fields);
        } else {
            // Only a terminal demand can be narrower than the class.
            // Emit the hidden columns at their original offsets. Later
            // relays can then borrow the entire resulting table.
            let mut wider = shape.clone();
            for (key, child) in &mut wider {
                if let Some(&known) = fields.get(key) {
                    g.omit_columns(1);
                    *child = known;
                } else {
                    self.ports.push(*child);
                    *child = g.port();
                }
            }
            g.product(id, wider, false);
            *model = id;
        }
        true
    }
}

#[cfg(test)]
mod tests;
