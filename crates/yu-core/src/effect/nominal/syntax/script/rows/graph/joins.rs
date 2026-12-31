//! §4.7b. A constructor on one incoming edge is a lower bound, not
//! evidence that a neighbouring input has the same constructor.
use super::*;

mod branch_inputs;
mod fixed_products;
mod literal_sources;
mod option_lists;
mod order;
mod reads;

pub(super) use order::JoinMap;

// Product fields can be recursive through a nominal type only, but a
// long spine of tuples need not be compared to its end.
const FIELD_DEPTH: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Heads<T> {
    Empty,
    One(T),
    Mixed,
}

// §6.5. A case payload or the result of a call can acquire its
// constructor only after closing the links independent of the join.
// Matching products and lists retain their ordinary decomposition.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Branch {
    Scalar,
    Product,
    List,
}

impl<T: PartialEq> Heads<T> {
    fn include(&mut self, other: Self) -> bool {
        if *self == other || other == Self::Empty || *self == Self::Mixed {
            return false;
        }
        *self = if *self == Self::Empty {
            other
        } else {
            Self::Mixed
        };
        true
    }
}

// A structure whose parameters are only read from it. The join of its
// uses is one use at the join of the parameters.
pub(super) fn by_slot(head: &Head) -> bool {
    matches!(head.owner, Nominal::Projected(_)) && casts::covariant(head)
}

fn is_enum(head: &Head) -> bool {
    matches!(head.owner, Nominal::Enum(_) | Nominal::MultiEnum(_))
}

fn disagree(shapes: &shape::JoinProbe<'_>, known: &[bool], x: Id, y: Id, depth: usize) -> bool {
    let Some(depth) = depth.checked_sub(1) else {
        return false;
    };
    match (shapes.variant(x), shapes.variant(y)) {
        (Some((a, x)), Some((b, y))) => {
            a.owner != b.owner || by_slot(a) && disagree(shapes, known, *x, *y, depth)
        }
        (Some(_), None) => known[shapes.representative(y)],
        (None, Some(_)) => known[shapes.representative(x)],
        (None, None) => {
            let (Some(a), Some(b)) = (shapes.product(x), shapes.product(y)) else {
                return false;
            };
            a.keys().eq(b.keys())
                && a.values()
                    .zip(b.values())
                    .any(|(&x, &y)| disagree(shapes, known, x, y, depth))
        }
    }
}

// Only representatives touching a cut edge need adjacency and witness
// lists. Reuse the first-source array as an index. Slot zero is the
// shared empty row for all other ports, including isolated demands.
struct JoinGraph {
    slots: Vec<usize>,
    rows: Vec<JoinRow>,
}

#[derive(Default)]
struct JoinRow {
    incoming: ProductLinks,
    outgoing: ProductLinks,
    kinds: ProductLinks,
}

impl JoinGraph {
    fn new(mut slots: Vec<usize>, edges: impl Iterator<Item = (Id, Id)> + Clone) -> Self {
        slots.fill(0);
        let mut count = 1;
        for (s, t) in edges.clone() {
            for i in [s, t] {
                if slots[i] == 0 {
                    slots[i] = count;
                    count += 1;
                }
            }
        }
        let mut rows: Vec<_> = std::iter::repeat_with(JoinRow::default)
            .take(count)
            .collect();
        for (s, t) in edges {
            rows[slots[s]].outgoing.push(t);
            rows[slots[t]].incoming.push(s);
        }
        Self { slots, rows }
    }

    // Retain the original port order for the bounded product probe.
    fn active(&self) -> impl Iterator<Item = (Id, &JoinRow)> {
        self.slots
            .iter()
            .enumerate()
            .filter_map(|(i, &slot)| (slot != 0).then(|| (i, &self.rows[slot])))
    }

    fn add_kind(&mut self, target: Id, source: Id) {
        let slot = self.slots[target];
        debug_assert_ne!(slot, 0);
        self.rows[slot].kinds.push(source);
    }

    fn closure(&self, mut work: Vec<Id>, edges: fn(&JoinRow) -> &[Id]) -> Vec<Id> {
        let mut seen = vec![false; self.slots.len()];
        let mut out = Vec::new();
        while let Some(i) = work.pop() {
            if !std::mem::replace(&mut seen[i], true) {
                out.push(i);
                work.extend_from_slice(edges(&self[i]));
            }
        }
        out
    }
}

impl std::ops::Index<Id> for JoinGraph {
    type Output = JoinRow;

    fn index(&self, port: Id) -> &JoinRow {
        &self.rows[self.slots[port]]
    }
}

// §4.7b, §6.5. Matching products join one field at a time.
// Only the divergent fields receive a plan. A neighbouring sequence
// still flows to the common slot, including its invariant bounds.
#[derive(Clone)]
enum Mixed {
    Whole,
    Branch(Rc<std::cell::OnceCell<Id>>),
    Fields(Rc<Product<Option<Mixed>>>),
}

// Shape closure does not store scalar bounds. For indirect tuple
// components keep one bit per class with a supplied scalar. A class
// inferred from a structural demand alone cannot set this bit.
struct ItemShapes {
    classes: shape::Classes,
    scalars: Vec<bool>,
}

impl ItemShapes {
    fn scalar(&self, i: Id) -> bool {
        self.scalars.get(self.classes.representative(i)) == Some(&true)
    }
}

impl Mixed {
    // A plan may be shared by different constructors at an append.
    // Allocate the join in the real graph only after probing succeeds.
    fn branch() -> Self {
        Self::Branch(Rc::default())
    }

    fn branches(&self) -> bool {
        match self {
            Self::Branch(_) => true,
            Self::Whole => false,
            Self::Fields(parts) => parts.values().flatten().any(Mixed::branches),
        }
    }
}

impl Graph {
    // A written tuple contract supplies every position even if the
    // function is never called. A product created by a pattern or a
    // later field demand supplies no such witness. Record annotations
    // remain open to additional fields from their actual producers.
    pub(super) fn item_product(&self, id: Id) -> Option<&Product<Id>> {
        let fields = self.products.get(&id)?;
        (self.closed_product(id)
            || self.declared_record_presence.contains_key(&id) && product::tuple(fields))
        .then_some(fields)
    }

    // §6.5. A literal contributes lower bounds to a fresh center. Keep
    // incompatible products separate until the consumer's demands are
    // known. Do not cut the invariant links of an existing list.
    pub(in super::super) fn prepare_literals(&mut self) -> Option<ShapeWork> {
        let option_fields = self.option_owner.is_some() && self.variants.len() >= 2;
        let product_branches = !self.covariant_joins.is_empty()
            && (option_fields || !self.declared_record_presence.is_empty());
        if self.products.is_empty() && self.list_heads.len() < 2
            || self.pending.len() < 2
            || self.list_heads.is_empty() && !product_branches
        {
            return None;
        }
        if self.casts.is_some() || self.families.is_some() {
            self.literal_alternatives(option_fields);
            return None;
        }
        // A call can rewrite the stream. A write has a distinct cut
        // which still uses exactly the original equations.
        let calls = !self.pending_calls.is_empty();
        let writes = !self.indexed_writes.is_empty();
        let mut work = match ShapeWork::plan(self) {
            ShapeWork::Closed(m) if m.covers_literals(self) => {
                return (!calls).then_some(if writes {
                    ShapeWork::BeforeWrites(m)
                } else {
                    ShapeWork::Closed(m)
                });
            }
            work => work,
        };
        let changed = self.literal_alternatives(option_fields);
        if calls || writes {
            return None;
        }
        if changed {
            work = ShapeWork::Separate;
        }
        Some(work)
    }

    // Return true if the original stream or any of its delayed
    // alternatives may have changed. Temporary writes are truncated.
    pub(super) fn literal_alternatives(&mut self, option_fields: bool) -> bool {
        let original = self.defaults.len();
        self.separate_recursive_rows();
        let mut inputs = JoinMap::<ProductLinks>::default();
        for &(from, to) in &self.pending {
            if self.constructor_center(to) || self.branch_join(to) && self.free_leaf(to) {
                inputs.entry(self.join_key(to)).or_default().push(from);
            }
        }
        let mut budget = self.structural_budget();
        let mut mixed = JoinMap::default();
        let (storage, writes) = self.stored_items(&inputs).unzip();
        let writes = writes.unwrap_or_default();
        // The extra edges are only for the literal and read probes.
        // Replacements are checked by resolve_writes after we choose
        // which components contribute separate lower bounds.
        let saved = self.pending.len();
        for &reads::Replacement { rhs, slot, .. } in &writes {
            self.pending.push_back((rhs, slot));
            inputs.get_mut(&self.join_key(slot)).unwrap().push(rhs);
        }
        let (shapes, origins) = self.literal_reads(&inputs, option_fields).unzip();
        for (to, mut sources) in inputs {
            if sources.len() < 2 {
                continue;
            }
            let mut aligned = storage.as_ref();
            if let Some(origins) = &origins {
                for id in &mut sources {
                    if let Some(&center) = origins.get(id) {
                        *id = center;
                        aligned = shapes.as_ref();
                    }
                }
            }
            if let Some(plan) = self.mixed_fields(&sources, FIELD_DEPTH, &mut budget, aligned, None)
            {
                mixed.insert(to, plan);
            }
        }
        self.joined_literals(
            &mut mixed,
            shapes.as_ref().or(storage.as_ref()),
            origins.as_ref(),
            option_fields,
        );
        self.pending.truncate(saved);
        if mixed.is_empty() {
            return self.defaults.len() != original;
        }
        for reads::Replacement { index, rhs, slot } in writes {
            if let Some(plan) = mixed.get(&self.join_key(slot)) {
                let value = self.mixed_product(rhs, plan);
                self.indexed_writes[index].2 = value;
            }
        }

        // The ordinary alternative check restores the flow if the
        // consumer has a fixed shape, including a later tuple read.
        let mut alternatives = Vec::new();
        let mut pending = std::mem::take(&mut self.pending);
        pending.retain(|&(from, to)| {
            let key = self.join_key(to);
            if let Some(plan) = mixed.get(&key)
                && (self.products.contains_key(&from)
                    || plan.branches()
                    || origins.as_ref().is_some_and(|map| map.contains_key(&from)))
            {
                alternatives.push((from, to));
                false
            } else {
                true
            }
        });
        self.pending = pending;
        for (from, to) in alternatives {
            match &mixed[&self.join_key(to)] {
                Mixed::Whole => self.alternative(from, to),
                plan => {
                    let value = self.mixed_product(from, plan);
                    self.flow(value, to);
                }
            }
        }
        // Decomposing a common tuple can expose a new join inside
        // the tuple, such as the second field of (x,x) and (x,[x]).
        self.separate_recursive_rows();
        true
    }

    // A map reopens the single-element constructor in its fold
    // step. Its result still contributes to a fresh destination.
    pub(super) fn constructor_center(&self, id: Id) -> bool {
        self.ports[id].literal_center()
            || self.ports[id].item_origin == ItemOrigin::Construction && self.branch_join(id)
    }

    // DefaultTuple.both. Each mixed component retains a separate
    // lower bound even if a pattern fixes the parent product.
    fn mixed_product(&mut self, from: Id, plan: &Mixed) -> Id {
        if let Mixed::Branch(shared) = plan {
            let v = *shared.get_or_init(|| {
                let v = self.port();
                self.note_branch_join(v);
                v
            });
            self.flow(from, v);
            return v;
        }
        let Mixed::Fields(parts) = plan else {
            // A reopened field can acquire a product through an alias.
            // Include the lower bound only after solving those links.
            let child = self.port();
            self.alternative(from, child);
            return child;
        };
        let mut items = if let Some(fields) = self.products.get(&from) {
            (**fields).clone()
        } else {
            // The spread still flows through its own Fold instance.
            // Demand exactly the fields supplied by every row.
            let items: Product<_> = parts.keys().map(|key| (key.clone(), self.port())).collect();
            let demand = self.port();
            self.product(demand, items.clone(), false);
            self.flow(from, demand);
            items
        };
        for (key, part) in parts.iter() {
            if let Some(part) = part
                && let Some(input) = items.get_mut(key)
            {
                *input = self.mixed_product(*input, part);
            }
        }
        let value = self.port();
        self.product(value, items, true);
        value
    }

    pub(super) fn list_joins(&self) -> impl Iterator<Item = Id> + '_ {
        // Dot selection probes suppress the dictionary requests.
        // An infix + still retains its two flow edges and carrier.
        self.operators
            .iter()
            .filter_map(|&(id, _, op)| (op == Arithmetic::Add).then_some(id))
            .chain(self.dense_ops.iter().filter_map(|&(_, _, id, op)| {
                (self.probing && op == Arithmetic::Add).then_some(id)
            }))
            .chain(self.ordered_joins())
    }

    // §4b.1, §6.5. Appends and branches returning lists share an
    // invariant element type across their open constructors. Compare
    // lower bounds together while keeping each original input edge.
    fn joined_literals(
        &mut self,
        mixed: &mut JoinMap<Mixed>,
        reads: Option<&ItemShapes>,
        origins: Option<&PortMap<Id>>,
        option_fields: bool,
    ) {
        let mut joins = self.list_joins().peekable();
        let mut nested = self
            .pending
            .iter()
            .filter_map(|&(from, to)| {
                (self.ports[to].literal_center()
                    && (self.nested_literal(from)
                        || reads
                            .and_then(|a| a.classes.variant(from))
                            .is_some_and(|(head, _)| self.option_head(head))))
                .then_some(to)
            })
            .peekable();
        let wrapped = option_fields
            || self.list_heads.len() >= 2
                && self
                    .ordered_items()
                    .filter(|&i| self.constructor_center(i))
                    .nth(1)
                    .is_some();
        if self.list_heads.len() < 2
            && !wrapped
            && joins.peek().is_none()
            && nested.peek().is_none()
        {
            return;
        }
        let options: PortSet = self
            .variants
            .values()
            .filter_map(|(head, child)| self.option_head(head).then_some(*child))
            .collect();
        let origin = |i| origins.and_then(|o| o.get(&i)).copied();
        let bound = |(from, to): (Id, Id)| {
            (self.ports[to].item_origin == ItemOrigin::Construction
                || options.contains(&to)
                || self.branch_join(to))
                && (self.item_product(from).is_some() || origin(from).is_some())
        };
        let candidate =
            |(from, to): (Id, Id)| self.ports[to].literal_center() && !bound((from, to));
        // bound ∪ (literal_center \ bound) = bound ∪ literal_center.
        // A constructor's own center needs no product lookup here.
        let selected = |(from, to): (Id, Id)| self.ports[to].literal_center() || bound((from, to));
        if !self.pending.iter().copied().any(selected) {
            return;
        }
        // Decompose the invariant list links, leaving only supplied
        // product bounds out. A fixed consumer keeps its own head.
        let mut shapes = self.initial_shapes();
        let edges = self.pending.iter().copied().filter(|&link| !selected(link));
        if shapes.close_stream(edges, &self.spreads).is_none() {
            return;
        }
        let mut slots = Vec::new();
        if wrapped
            && self
                .link_field_centers(&mut shapes, selected, &mut slots, reads)
                .is_none()
        {
            return;
        }
        let supplied = if self.pending.iter().copied().any(candidate)
            || !self.defaults.is_empty()
            || !self.covariant_joins.is_empty()
            || !self.elements.is_empty()
        {
            let Some(supplied) =
                self.group_mixed_items(&mut shapes, mixed, candidate, reads, origins)
            else {
                return;
            };
            supplied
        } else {
            PortSet::default()
        };
        if self.connect_literal_views(&mut shapes).is_none() {
            return;
        }
        let local = ItemShapes {
            classes: shapes,
            scalars: Vec::new(),
        };
        let shapes = &local.classes;
        let root = |i| shapes.representative(i);
        let mut seen = PortSet::default();
        let mut groups = JoinMap::<ProductLinks>::default();
        for mut id in joins
            .filter_map(|join| shapes.list(join))
            .chain(self.ordered_joins())
            .chain(nested)
            .chain(slots)
            .chain(mixed.keys().map(|key| key.port))
            .chain(self.ordered_items().filter(|i| {
                (option_fields || !supplied.is_empty()) && self.ports[*i].literal_center()
            }))
        {
            while seen.insert(root(id)) {
                if let Some(child) = self.joined_child(shapes, id) {
                    id = child;
                } else {
                    if shapes.unstructured(id) || shapes.product(id).is_some_and(product::tuple) {
                        groups.entry(self.join_key(root(id))).or_default();
                    }
                    break;
                }
            }
        }
        if groups.is_empty() {
            return;
        }
        // Reopened element contracts keep their shared ports. Splitting
        // them into fresh tuples would detach a later ascription.
        let mut reopened = PortSet::default();
        let mut payloads = PortMap::<PortSet>::default();
        let mut occurs = PortSet::default();
        for &(from, to) in &self.pending {
            if let Some(inputs) = groups.get_mut(&self.join_key(root(to)))
                && bound((from, to))
            {
                let input = origin(from).unwrap_or(from);
                inputs.push(input);
                if let Some(fields) = self.item_product(input) {
                    // Most products occur just once. Avoid building a
                    // second index for a small tuple, and remember wide
                    // products across all the joins which receive them.
                    let recursive = if fields.len() <= 8 {
                        fields.values().any(|&i| root(i) == root(to))
                    } else {
                        payloads
                            .entry(input)
                            .or_insert_with(|| fields.values().map(|&i| root(i)).collect())
                            .contains(&root(to))
                    };
                    if recursive {
                        occurs.insert(root(to));
                    }
                }
                if !self.ports[to].literal_center()
                    && !self.branch_join(to)
                    && !options.contains(&to)
                {
                    reopened.insert(root(to));
                }
            }
        }
        // A stored scalar may already supply the center directly.
        for (i, p) in self.ports.iter().enumerate() {
            if p.lower != Bound::NEVER
                && let Some(inputs) = groups.get_mut(&self.join_key(root(i)))
            {
                inputs.push(i);
            }
        }
        let mut budget = self.structural_budget();
        let mut plans = PortMap::default();
        for (key, inputs) in groups {
            let id = key.port;
            if occurs.contains(&id) {
                plans.insert(id, Mixed::Whole);
                continue;
            }
            if let Some(plan) = self.mixed_fields(
                &inputs,
                FIELD_DEPTH,
                &mut budget,
                Some(reads.unwrap_or(&local)),
                Some(&supplied),
            ) {
                let plan = if reopened.contains(&id) {
                    Mixed::Whole
                } else {
                    plan
                };
                plans.insert(id, plan);
            }
        }
        if plans.is_empty() {
            return;
        }
        for &(from, to) in &self.pending {
            if let Some(plan) = plans.get(&root(to))
                && bound((from, to))
                && !matches!(mixed.get(&self.join_key(to)), Some(Mixed::Branch(_)))
            {
                mixed.insert(self.join_key(to), plan.clone());
            }
        }
        self.mark_joined_items(shapes, &plans);
    }

    // In a + [x] + [((x,1),2)] the free argument is both an
    // element and part of another element. Joining their skeletons
    // would force a finite product to contain itself.
    fn separate_recursive_rows(&mut self) {
        let payloads: PortSet = self
            .variants
            .iter()
            .filter_map(|(&owner, (head, item))| {
                (self.enum_sites.get(&owner) == Some(&true) && self.option_head(head))
                    .then_some(*item)
            })
            .collect();
        let join = |to| {
            self.constructor_center(to)
                || (self.branch_join(to) || payloads.contains(&to)) && self.free_leaf(to)
        };
        if !self.pending.iter().any(|&(from, to)| {
            join(to) && self.free_leaf(from) && self.ports[from].lower == Bound::NEVER
        }) {
            return;
        }
        // When every arm supplies an option, its payloads, not
        // the common option constructor, can form the cycle.
        let mut other = Vec::new();
        if !payloads.is_empty() {
            other.resize(self.ports.len(), false);
            for &(from, to) in &self.pending {
                if self.option_payload(from).is_none() {
                    other[to] = true;
                }
            }
        }
        let bound = |(from, to)| {
            join(to)
                && (self.item_product(from).is_some()
                    || self.has_list(from)
                    || (self.constructor_center(to) || !other.is_empty() && other[to])
                        && (self.option_payload(from).is_some()
                            || !other.is_empty() && self.branch_join(from) && !other[from]))
        };
        let Some(first) = self.pending.iter().copied().position(bound) else {
            return;
        };
        // Keep the exact subsequence removed from the shape equations.
        // The prefix has already passed the test. Visit the suffix once,
        // preserving both FIFO order and repeated edges.
        let mut bounds = vec![self.pending[first]];
        let edges = self.pending.iter().take(first).copied().chain(
            self.pending
                .iter()
                .skip(first + 1)
                .copied()
                .filter(|&link| {
                    if bound(link) {
                        bounds.push(link);
                        false
                    } else {
                        true
                    }
                }),
        );
        let mut shapes = self.initial_shapes();
        if shapes.close_stream(edges, &self.spreads).is_none() {
            return;
        }
        // A successful close_stream has already compressed the classes.
        let mut pending = Vec::new();
        let mut seen = PortSet::default();
        let mut budget = self.structural_budget();
        let mut separate = HashSet::new();
        for (source, to) in bounds {
            if !shapes.unstructured(to) {
                continue;
            }
            let target = shapes.representative(to);
            pending.clear();
            seen.clear();
            pending.push(source);
            while let Some(i) = pending.pop() {
                let root = shapes.representative(i);
                if root == target {
                    separate.insert((source, to));
                    break;
                }
                if !seen.insert(root) {
                    continue;
                }
                if let Some(fields) = shapes.product(i) {
                    if budget < fields.len() {
                        return;
                    }
                    budget -= fields.len();
                    pending.extend(fields.values().copied());
                } else if let Some(child) = self.joined_child(&shapes, i) {
                    if budget == 0 {
                        return;
                    }
                    budget -= 1;
                    pending.push(child);
                }
            }
        }
        if !separate.is_empty() {
            // All options contributing to a recursive alternative
            // travel together, including an empty case with no payload.
            let affected: PortSet = separate
                .iter()
                .filter_map(|&(from, to)| self.option_payload(from).map(|_| to))
                .collect();
            for &(from, to) in &self.pending {
                if affected.contains(&to) && self.option_payload(from).is_some() {
                    separate.insert((from, to));
                }
            }
            self.pending.retain(|edge| {
                if separate.contains(edge) {
                    self.defaults.push(Choice::alternative(edge.0, edge.1));
                    false
                } else {
                    true
                }
            });
        }
    }

    fn nested_literal(&self, id: Id) -> bool {
        self.has_list(id) || self.option_payload(id).is_some()
    }

    fn joined_child(&self, shapes: &shape::Classes, id: Id) -> Option<Id> {
        shapes.list(id).or_else(|| {
            let (head, item) = shapes.variant(id)?;
            self.option_head(head).then_some(*item)
        })
    }

    // Resolve Fold forwarding before comparing a nested write with
    // the stored constructors. An indexed branch arm may also return
    // the original element alongside a tuple fallback.
    fn connect_literal_views(&self, shapes: &mut shape::Classes) -> Option<()> {
        let writes = !self.indexed_writes.is_empty();
        if !self.elements.is_empty() && (writes || !self.covariant_joins.is_empty()) {
            let arms: PortSet = if writes {
                PortSet::default()
            } else {
                self.pending
                    .iter()
                    .filter_map(|&(from, to)| self.branch_join(to).then_some(from))
                    .collect()
            };
            let values = self
                .elements
                .iter()
                .filter_map(|&(source, ref key, item)| {
                    if key.as_ref().is_some_and(|s| s.declaration.is_some()) {
                        return None;
                    }
                    let center = shapes.list(source)?;
                    let option = |id| {
                        shapes
                            .variant(id)
                            .is_some_and(|(head, _)| self.option_head(head))
                    };
                    (writes || arms.contains(&item) || option(center) && option(item))
                        .then_some((center, item))
                })
                .collect::<Vec<_>>();
            if !values.is_empty() {
                shapes.close_stream(values.into_iter(), &self.spreads)?;
            }
        }
        if writes {
            let nested = self
                .indexed_writes
                .iter()
                .filter(|&&(_, _, rhs, old, _)| old.is_none() && self.nested_literal(rhs))
                .filter_map(|&(center, _, rhs, _, _)| Some((rhs, shapes.list(center)?)))
                .collect::<Vec<_>>();
            if !nested.is_empty() {
                shapes.close_stream(nested.into_iter(), &self.spreads)?;
            }
        }
        Some(())
    }

    // Keep the common list or option that supplies a deferred tuple.
    // A list pattern can use the same head to identify the payload of
    // a neighbouring case arm.
    fn mark_joined_items(&mut self, shapes: &shape::Classes, plans: &PortMap<Mixed>) {
        if !self.has_nominal_heads() {
            return;
        }
        let mut shared = Vec::new();
        let mut budget = self.structural_budget();
        for id in self.list_joins().chain(self.ordered_items()) {
            let mut p = id;
            while budget != 0 {
                budget -= 1;
                let Some(item) = self.joined_child(shapes, p) else {
                    break;
                };
                if plans.contains_key(&shapes.representative(item)) && shapes.unstructured(item) {
                    shared.push(id);
                    break;
                }
                p = item;
            }
        }
        for id in shared {
            self.ports[id].set_joined_items(true);
        }
    }

    // Compare all supplied heads at each field. An unknown first element
    // cannot hide a scalar and a tuple supplied by later elements.
    fn mixed_fields(
        &self,
        sources: &[Id],
        depth: usize,
        budget: &mut usize,
        aligned: Option<&ItemShapes>,
        supplied: Option<&PortSet>,
    ) -> Option<Mixed> {
        if sources.len() < 2 || depth == 0 || *budget < sources.len() {
            return None;
        }
        *budget -= sources.len();
        if supplied.is_some_and(|s| sources.iter().any(|x| s.contains(x))) {
            return Some(Mixed::branch());
        }
        let products = sources
            .iter()
            .filter_map(|&i| self.item_product(i).or_else(|| aligned?.classes.product(i)))
            .collect::<smallvec::SmallVec<[_; 2]>>();
        let scalar = sources
            .iter()
            .any(|&i| self.ports[i].lower != Bound::NEVER || aligned.is_some_and(|a| a.scalar(i)));
        if products.len() != sources.len() {
            // Replaying two record constructors can split one source
            // variable across several ports. A field cannot have the
            // same finite shape as a product containing that field.
            if !products.is_empty()
                && let Some(view) = aligned
            {
                let shapes = &view.classes;
                let free: PortSet = sources
                    .iter()
                    .filter(|&&i| shapes.unstructured(i))
                    .map(|&i| shapes.representative(i))
                    .collect();
                for fields in &products {
                    *budget = budget.checked_sub(fields.len())?;
                    if fields
                        .values()
                        .any(|&i| free.contains(&shapes.representative(i)))
                    {
                        return Some(Mixed::Whole);
                    }
                }
            }
            let list = sources
                .iter()
                .any(|&i| self.has_list(i) || aligned.is_some_and(|a| a.classes.list(i).is_some()));
            let option = sources.iter().any(|&i| {
                self.option_payload(i).is_some()
                    || aligned.is_some_and(|a| {
                        a.classes
                            .variant(i)
                            .is_some_and(|(h, _)| self.option_head(h))
                    })
            });
            if option && let Some(view) = aligned {
                let children: ProductLinks = sources
                    .iter()
                    .filter_map(|&i| {
                        let (head, item) = view.classes.variant(i)?;
                        self.option_head(head).then_some(*item)
                    })
                    .collect();
                if self
                    .mixed_fields(&children, depth - 1, budget, aligned, supplied)
                    .is_some_and(|p| {
                        p.branches()
                            || children
                                .iter()
                                .any(|&i| self.joined_child(&view.classes, i).is_some())
                    })
                {
                    return Some(Mixed::branch());
                }
            }
            if list && option || (list || option) && (scalar || !products.is_empty()) {
                return Some(Mixed::branch());
            }
        }
        let Some((&first, others)) = products.split_first() else {
            return None;
        };
        if scalar {
            return Some(Mixed::Whole);
        }
        let tuple = product::tuple(first);
        let mut same_keys = true;
        for &fields in others {
            if tuple != product::tuple(fields) || tuple && fields.len() != first.len() {
                return Some(Mixed::Whole);
            }
            same_keys &= fields.keys().eq(first.keys());
        }
        if others.is_empty() {
            return None;
        }
        if !same_keys {
            // Keep the original rows for width alignment. A field
            // absent from the first row can still have incompatible
            // bounds in later rows. Visit only the written fields.
            if !sources.iter().all(|&id| self.closed_product(id)) {
                return None;
            }
            let mut columns = Product::<ProductLinks>::new();
            for fields in products {
                *budget = budget.checked_sub(fields.len())?;
                for (key, &id) in fields {
                    columns.entry(key.clone()).or_default().push(id);
                }
            }
            let mut parts = Product::new();
            for (key, ids) in columns {
                if let Some(plan) = self.mixed_fields(&ids, depth - 1, budget, aligned, supplied) {
                    parts.insert(key, Some(plan));
                }
            }
            return (!parts.is_empty()).then(|| Mixed::Fields(Rc::new(parts)));
        }
        let componentwise = products.len() == sources.len();
        let mut parts = Product::new();
        for key in first.keys() {
            if *budget < sources.len() {
                break;
            }
            let children = products
                .iter()
                .map(|row| row[key])
                .collect::<ProductLinks>();
            if let Some(plan) = self.mixed_fields(&children, depth - 1, budget, aligned, supplied) {
                if !componentwise {
                    return Some(Mixed::Whole);
                }
                parts.insert(key.clone(), Some(plan));
            }
        }
        if parts.is_empty() {
            return None;
        }
        for key in first.keys() {
            parts.entry(key.clone()).or_insert(None);
        }
        Some(Mixed::Fields(Rc::new(parts)))
    }

    pub(super) fn has_nominal_heads(&self) -> bool {
        self.variants
            .values()
            .any(|(head, _)| is_enum(head) || matches!(head.owner, Nominal::Projected(_)))
    }

    // After successful closure a class has a structural head exactly
    // when one of its original ports did. Scalar lower and upper bounds
    // can come from different aliases, so collect both independently.
    fn join_evidence(&self, shapes: &shape::JoinProbe<'_>) -> (Vec<bool>, Vec<bool>) {
        let mut known = vec![false; self.ports.len()];
        let mut demanded = vec![false; self.ports.len()];
        for (i, p) in self.ports.iter().enumerate() {
            let root = shapes.representative(i);
            if i == root && !shapes.unstructured(i) {
                known[i] = true;
                demanded[i] = true;
            } else {
                known[root] |= p.lower != Bound::NEVER;
                demanded[root] |= p.upper.is_some();
            }
        }
        (known, demanded)
    }

    // Sources of one shape are decomposed together, which equates their
    // fields. That is wrong once a structure meets anything else, at the
    // join or inside a common tuple or structure. Return those sources.
    fn disagreeing(
        shapes: &shape::JoinProbe<'_>,
        edges: &mut JoinGraph,
        known: &[bool],
    ) -> Vec<Id> {
        let same_kind = |a, b| match (shapes.product(a), shapes.product(b)) {
            (Some(a), Some(b)) => a.keys().eq(b.keys()),
            (a, b) => a.is_none() && b.is_none(),
        };
        // One source of each kind is enough to find a disagreement, so a
        // join passes on only those, not every source above it.
        let mut mixed = Vec::new();
        let mut work: Vec<(Id, Id)> = edges
            .active()
            .flat_map(|(t, row)| row.incoming.iter().map(move |&s| (s, t)))
            .filter(|&(s, _)| known[s])
            .collect();
        while let Some((s, t)) = work.pop() {
            if s == t || edges[t].kinds.contains(&s) {
                continue;
            }
            if edges[t].incoming.len() > 1
                && edges[t]
                    .kinds
                    .iter()
                    .any(|&k| disagree(shapes, known, k, s, FIELD_DEPTH))
            {
                mixed.push(t);
            } else if !edges[t].kinds.iter().any(|&k| same_kind(k, s)) {
                edges.add_kind(t, s);
                work.extend(edges[t].outgoing.iter().map(|&next| (s, next)));
            }
        }
        // A later join meets the same sources, and every source above a
        // mixed join takes part in it.
        if mixed.is_empty() {
            return mixed;
        }
        let mixed = edges.closure(mixed, |row| &row.outgoing);
        let mut above = edges.closure(mixed, |row| &row.incoming);
        above.retain(|&s| known[s]);
        above
    }

    // Ignore repeated edges from one source. Only a second distinct
    // source warrants looking up the destination's shape and polarity.
    // The first-source buffer becomes the cut graph's dense slot table.
    fn join_targets(&self, eligible: impl Fn(Id) -> bool) -> Option<(Vec<Id>, Vec<bool>)> {
        let (any, first, joins) = self.pending_joins(eligible);
        any.then_some((first, joins))
    }

    fn pending_joins(&self, eligible: impl Fn(Id) -> bool) -> (bool, Vec<Id>, Vec<bool>) {
        let mut first = vec![Id::MAX; self.ports.len()];
        let mut joins = vec![false; self.ports.len()];
        let mut any = false;
        for &(s, t) in &self.pending {
            if first[t] == Id::MAX {
                first[t] = s;
            } else if first[t] != s && !joins[t] && eligible(t) && self.free_leaf(t) {
                joins[t] = true;
                any = true;
            }
        }
        (any, first, joins)
    }

    pub(super) fn mixed_branch_heads(&self) -> bool {
        !self.covariant_joins.is_empty()
            && (!self.products.is_empty() || !self.list_heads.is_empty())
    }

    // A heterogeneous branch can be the first clash in ordinary
    // shape closure. A different field of the same product can
    // independently link two incompatible sequence declarations.
    pub(super) fn sequence_join_conflict(&self, partial: &shape::Classes) -> bool {
        if self.sequence_conflict(partial) {
            return true;
        }
        if self.list_heads.len() < 2 || self.covariant_joins.is_empty() {
            return false;
        }
        let Some((_, joins)) =
            self.join_targets(|id| self.branch_join(id) && !self.ports[id].joined_items())
        else {
            return false;
        };
        let mut shapes = self.initial_shapes();
        if shapes
            .close_stream(
                self.pending.iter().copied().filter(|&(_, t)| !joins[t]),
                &self.spreads,
            )
            .is_some()
        {
            return false;
        }
        shapes.compress();
        self.sequence_conflict(&shapes)
    }

    // include_default can separate two products into lower bounds with
    // no ordinary join edges. Their corresponding sequence fields must
    // still share a center, as in [(1,x), (2,y), 0].
    pub(super) fn deferred_sequences(&self) -> bool {
        self.list_heads.len() >= 2 && !self.product_bounds.is_empty()
    }

    pub(super) fn split_join_bounds(&mut self) {
        let nominal_heads = self.has_nominal_heads();
        let deferred = self.deferred_sequences();
        if !deferred && (self.pending.len() < 2 || !nominal_heads && !self.mixed_branch_heads()) {
            return;
        }
        let (any, first, mut joins) = self.pending_joins(|id| {
            !self.ports[id].joined_items() && (nominal_heads || self.branch_join(id))
        });
        if !any && !deferred {
            return;
        }
        let option_lists = !self.list_heads.is_empty()
            && self.option_owner.is_some()
            && self
                .variants
                .values()
                .any(|(head, _)| self.option_head(head));
        self.list_join_centers(&mut joins, option_lists);
        let Some(mut shapes) = shape::JoinProbe::for_joins(
            self.initial_arrows(),
            &self.products,
            self.list_pairs(),
            &self.variants,
            &self.pending,
            &joins,
            &self.spreads,
        ) else {
            return;
        };
        if self
            .restore_join_demands(&mut shapes, &mut joins, option_lists)
            .is_none()
        {
            return;
        }
        // A cut needs a structural seed. It also needs a path
        // from a structured class to an undemanded one. The first edge
        // entering an unknown class witnesses the latter, even if a
        // common enum head travels on through several aliases. The two
        // witnesses need not be the same edge.
        let mut seed = false;
        let mut open = false;
        // Preserve the direction of a computed read. A demand on the
        // read was restored above. Unstructured reads can still supply
        // an alternative to a later slot, including through a map.
        let reads = self.elements.iter().filter_map(|&(s, ref key, t)| {
            if key.as_ref().is_some_and(|k| k.declaration.is_some()) {
                return None;
            }
            let item = shapes.list(s)?;
            (self.constructor_center(item) && shapes.unstructured(item) && shapes.unstructured(t))
                .then_some((item, t))
        });
        let cut_edges = self
            .pending
            .iter()
            .copied()
            .filter(|&(_, t)| joins[t])
            .chain(self.delayed_items())
            .chain(reads);
        for (s, t) in cut_edges.clone() {
            if !shapes.unstructured(s) {
                seed |= shapes.product(s).is_some()
                    || shapes.variant(s).is_some()
                    || shapes.list(s).is_some();
                open |= shapes.unstructured(t);
                if seed && open {
                    break;
                }
            }
        }
        // Check cycles before any recursive field comparison. Leave
        // conflicts and all original obligations to the diagnostic pass.
        if !seed || !open || shapes.acyclic().is_none() {
            return;
        }
        let root = |id| shapes.representative(id);

        let cuts = cut_edges.map(|(s, t)| (root(s), root(t)));
        let mut edges = JoinGraph::new(first, cuts);
        let (known, mut demanded) = self.join_evidence(&shapes);
        let mut work = Vec::new();
        let inputs = self.branch_inputs(&shapes, &edges, &known, &mut demanded, &mut work);
        // Nominal unions can also separate heads inside a common
        // product. Branch joins below compare only the outer heads.
        let mut nominal = vec![false; self.ports.len()];
        work.extend(
            self.variants
                .iter()
                .filter(|(_, (head, _))| is_enum(head))
                .map(|(&s, _)| root(s)),
        );
        work.extend(Self::disagreeing(&shapes, &mut edges, &known));
        while let Some(t) = work.pop() {
            if !nominal[t] {
                nominal[t] = true;
                work.extend_from_slice(&edges[t].outgoing);
            }
        }
        // A common head with atomic parameters can be decomposed
        // immediately. Keep it available to companion lookup. A
        // structured parameter can itself be the other alternative
        // (x | just x), so it needs a separate directed projection.
        let atomic = |v| shapes.unstructured(v);
        // Propagate the common head through nested and recursive
        // joins. A back edge by itself supplies no extra alternative.
        // Every alias has the same head. For an unstructured class
        // known[t] records exactly whether any alias supplied a lower.
        let slot = |t| edges.slots[t];
        let mut lower = vec![Heads::Empty; edges.rows.len()];
        let mut branches = vec![Heads::Empty; edges.rows.len()];
        for (t, row) in edges.active() {
            if row.outgoing.is_empty() {
                continue;
            }
            let head = match shapes.variant(t) {
                Some((head, item)) => match head.owner {
                    Nominal::Enum(_) if atomic(*item) => Heads::One(head.owner),
                    // A closed sum has no parameters to join. Its empty
                    // parameter product can itself come from a join.
                    Nominal::MultiEnum(_) if head.layout.as_ref().is_some_and(|l| l.arity == 0) => {
                        Heads::One(head.owner)
                    }
                    Nominal::MultiEnum(_)
                        if shapes
                            .product(*item)
                            .is_some_and(|fields| fields.values().all(|&v| atomic(v))) =>
                    {
                        Heads::One(head.owner)
                    }
                    _ => Heads::Mixed,
                },
                None if !row.incoming.is_empty() && !known[t] => continue,
                None => Heads::Mixed,
            };
            lower[slot(t)] = head;
            branches[slot(t)] = match shapes.head(t) {
                shape::Shape::Unknown if known[t] => Heads::One(Branch::Scalar),
                shape::Shape::Product(_) => Heads::One(Branch::Product),
                shape::Shape::List(_) => Heads::One(Branch::List),
                _ => Heads::Empty,
            };
            work.push(t);
        }
        while let Some(s) = work.pop() {
            let head = lower[slot(s)];
            let branch = branches[slot(s)];
            for &t in &edges[s].outgoing {
                let changed = lower[slot(t)].include(head);
                if branches[slot(t)].include(branch) || changed {
                    work.push(t);
                }
            }
        }
        let mut shared = Vec::new();
        if !self.list_heads.is_empty() {
            let mut budget = self.structural_budget();
            for (t, row) in edges.active() {
                if (nominal[t]
                    || branches[slot(t)] == Heads::Mixed
                    || deferred && branches[slot(t)] == Heads::One(Branch::Product))
                    && !demanded[t]
                    && row.incoming.len() > 1
                    && self
                        .shared_sequence_slots(
                            &shapes,
                            &edges,
                            &row.incoming,
                            &mut budget,
                            &mut shared,
                        )
                        .is_none()
                {
                    // Leave every equation in place on an incomplete probe.
                    return;
                }
            }
        }
        #[cfg(test)]
        let mut evidence = inputs.evidence;
        self.pending.retain(|&(s, t)| {
            #[cfg(test)]
            if let Some(r) = &mut evidence
                && joins[t]
                && self.ports[t].branch_join()
                && !nominal[root(t)]
                && branches[slot(root(t))] != Heads::Mixed
                && branches[slot(root(s))] == Heads::One(Branch::Product)
            {
                r.candidate((s, t), (root(s), root(t)));
            }
            if !joins[t] || demanded[root(t)] {
                return true;
            }
            let from = slot(root(s));
            let to = slot(root(t));
            let separate = self.ports[t].branch_join()
                && (branches[to] == Heads::Mixed
                    && matches!(branches[from], Heads::One(Branch::List | Branch::Product))
                    || inputs.marked[to] && branches[from] == Heads::One(Branch::Product));
            if separate
                || nominal[root(t)]
                    && !matches!(lower[to], Heads::One(_))
                    && (matches!(lower[from], Heads::One(_)) || !atomic(s))
            {
                self.product_bounds.entry(t).or_default().push(s);
                return false;
            }
            true
        });
        #[cfg(test)]
        if let Some(r) = evidence {
            r.finish(self, &edges, &inputs.marked);
        }
        for sources in shared {
            let common = self.port();
            for id in sources {
                self.flow(id, common);
            }
        }
    }
}

// Project the join of covariant constructors slot by slot. Reuse
// the actual parameter identities, including shared effect variables.
impl Ty {
    pub(super) fn join(mut parts: Vec<Self>) -> Self {
        let mut out = Vec::new();
        let mut index = HashMap::<Nominal, usize>::new();
        let mut vars = Vec::new();
        let mut bound = Bound::NEVER;
        // A forwarded alternative can itself be the result of a
        // join. Decompose it in source order at this same slot.
        parts.reverse();
        while let Some(part) = parts.pop() {
            match part {
                Ty::Union(more) => parts.extend(more.into_iter().rev()),
                Ty::Top => return Ty::Top,
                Ty::Output(ids, b) => {
                    vars.extend(ids);
                    bound = bound.join(b);
                }
                // A variable head is shared by its saturated occurrences.
                // Joining their slots independently can select one head
                // from a different alternative. Keep each application
                // intact until there is a common demand (§4.2).
                Ty::Enum(head, item)
                    if matches!(item.as_ref(), Ty::Product(_, layout)
                        if layout.enum_parameters.is_some()) =>
                {
                    out.push(Ty::Enum(head, item));
                }
                Ty::Enum(head, item)
                    if matches!(head.owner, Nominal::Enum(_) | Nominal::MultiEnum(_))
                        || by_slot(&head) =>
                {
                    let i = *index.entry(head.owner).or_insert(out.len());
                    if let Some(Ty::Enum(_, previous)) = out.get_mut(i) {
                        match (head.owner, previous.as_mut(), *item) {
                            (
                                Nominal::MultiEnum(_) | Nominal::Projected(_),
                                Ty::Product(left, _),
                                Ty::Product(right, _),
                            ) => {
                                for (key, ty) in right {
                                    left.get_mut(&key).unwrap().join_with(ty);
                                }
                            }
                            (_, left, right) => left.join_with(right),
                        }
                    } else {
                        out.push(Ty::Enum(head, item));
                    }
                }
                Ty::Product(right, layout) if layout.closed() => {
                    let same = out.iter_mut().find_map(|ty| match ty {
                        Ty::Product(left, layout)
                            if layout.closed() && left.keys().eq(right.keys()) =>
                        {
                            Some(left)
                        }
                        _ => None,
                    });
                    match same {
                        Some(left) => {
                            for (key, ty) in right {
                                left.get_mut(&key).unwrap().join_with(ty);
                            }
                        }
                        None => out.push(Ty::Product(right, layout)),
                    }
                }
                item => out.push(item),
            }
        }
        if !vars.is_empty() || bound != Bound::NEVER || out.is_empty() {
            vars.sort_unstable();
            vars.dedup();
            out.insert(0, Ty::Output(vars, bound));
        }
        if out.len() == 1 {
            out.pop().unwrap()
        } else {
            Ty::Union(out)
        }
    }

    fn join_with(&mut self, rhs: Ty) {
        let left = std::mem::replace(self, Ty::Output(vec![], Bound::NEVER));
        *self = Self::join(vec![left, rhs]);
    }
}

#[test]
fn join_rows_preserve_port_order_multiplicity_and_isolated_demands() {
    let input = [(8, 2), (8, 8), (1, 2), (8, 2), (8, 5)];
    let mut graph = JoinGraph::new(vec![Id::MAX; 10], input.into_iter());
    assert_eq!(
        graph.active().map(|(id, _)| id).collect::<Vec<_>>(),
        [1, 2, 5, 8]
    );
    assert_eq!(&graph[2].incoming[..], &[8, 1, 8]);
    assert_eq!(&graph[8].outgoing[..], &[2, 8, 2, 5]);
    graph.add_kind(2, 8);
    assert_eq!(&graph[2].kinds[..], &[8]);
    assert!(graph[3].kinds.is_empty());
    assert_eq!(graph.closure(vec![9, 2], |r| &r.incoming), [2, 8, 1, 9]);
}

#[test]
fn an_alias_can_supply_a_lower_or_demand_both_joins() {
    let mut g = Graph::default();
    let [a, b, c] = std::array::from_fn(|_| {
        let item = g.port();
        g.variant(
            Head {
                owner: Nominal::Enum(0),
                name: "choice".into(),
                layout: None,
            },
            item,
            true,
        )
    });
    let alias = g.port();
    let mid = g.port();
    let out = g.port();
    let consumer = g.port();
    g.flow(a, mid);
    g.flow(b, mid);
    g.flow(mid, alias);
    g.flow(alias, out);
    g.flow(c, out);
    g.flow(out, consumer);

    let mut common = g.clone();
    common.split_join_bounds();
    assert_eq!(common.pending, g.pending);
    assert!(common.product_bounds.is_empty());

    // The earlier port supplies a lower to a later representative.
    // An upper on a downstream alias must reach the first join too.
    g.supply(alias, Bound::scalar(Base::Int));
    let mut demanded = g.clone();
    demanded.require(consumer, Bound::scalar(Base::Int));
    demanded.split_join_bounds();
    assert_eq!(demanded.pending, g.pending);
    assert!(demanded.product_bounds.is_empty());

    g.split_join_bounds();
    assert_eq!(g.product_bounds[&mid], [a, b]);
    assert_eq!(g.product_bounds[&out], [c]);
    assert_eq!(g.pending, [(mid, alias), (alias, out), (out, consumer)]);
}

#[test]
fn a_nominal_cut_cannot_escape_a_cyclic_probe() {
    let mut g = Graph::default();
    let item = g.port();
    let choice = g.variant(
        Head {
            owner: Nominal::Enum(0),
            name: "choice".into(),
            layout: None,
        },
        item,
        true,
    );
    let scalar = g.literal(Bound::scalar(Base::Int));
    let out = g.port();
    g.flow(choice, out);
    g.flow(scalar, out);

    let mut valid = g.clone();
    valid.split_join_bounds();
    assert_eq!(valid.product_bounds[&out], [choice]);

    let element = g.port();
    let list = g.list(element, true);
    g.flow(list, element);
    let before = g.pending.clone();
    g.split_join_bounds();
    assert_eq!(g.pending, before);
    assert!(g.product_bounds.is_empty());
}

#[test]
fn borrowed_join_heads_match_owned_closure_on_aliases_and_cycles() {
    let mut g = Graph::default();
    g.port();
    g.port();
    for (item, name) in ["first", "second"].into_iter().enumerate() {
        g.variant(
            Head {
                owner: Nominal::Enum(0),
                name: name.into(),
                layout: None,
            },
            item,
            true,
        );
    }
    let edges: Vec<_> = (0..4)
        .flat_map(|s| (0..4).filter(move |&t| t != s).map(move |t| (s, t)))
        .collect();
    for mask in 0..1 << edges.len() {
        g.pending.clear();
        for (i, &(s, t)) in edges.iter().enumerate() {
            if mask & (1 << i) != 0 {
                g.flow(s, t);
            }
        }
        let joins = g
            .join_targets(|_| true)
            .map_or_else(|| vec![false; 4], |(_, targets)| targets);
        for (i, &join) in joins.iter().enumerate() {
            let count = g.pending.iter().filter(|&&(_, t)| t == i).count();
            assert_eq!(join, i < 2 && count > 1);
        }
        let mut owned = g.initial_shapes();
        let expected = owned.close_stream(
            g.pending.iter().copied().filter(|&(_, t)| !joins[t]),
            &g.spreads,
        );
        let probe = shape::JoinProbe::for_joins(
            g.initial_arrows(),
            &g.products,
            g.list_pairs(),
            &g.variants,
            &g.pending,
            &joins,
            &g.spreads,
        )
        .unwrap();
        assert_eq!(probe.acyclic(), expected, "mask {mask}");
        for i in 0..4 {
            assert_eq!(owned.representative(i), probe.representative(i));
            let identify = |(head, child): &(Head, Id)| (head.name.clone(), *child);
            assert_eq!(
                owned.variant(i).map(identify),
                probe.variant(i).map(identify)
            );
        }
    }
}
