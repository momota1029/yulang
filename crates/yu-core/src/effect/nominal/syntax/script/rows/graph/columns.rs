//! §3c.1, §4b.1, §4.7. Layouts of empty sequences and fold domains
//! survive the graph that solved them. Only real value flow from the
//! item or a captured binding can specialize a free leaf.
use super::super::super::super::binders;
use super::super::super::lists::{has_optional_field, opaque_shape, row_shape};
use super::*;

mod empty;
mod mapper;
#[cfg(test)]
mod returned;
use mapper::Mapper;

#[derive(Clone)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(in super::super::super) enum ColumnPlan {
    Fixed(RowShape),
    Scalar(Bound),
    Dynamic(AnyPosition),
    // Project the reply once per pair of graph ports. Its lexical
    // origins belong to a specific site, even when that reply is shared.
    Mapper(Rc<Mapper>, Rc<PortMap<Origin>>),
    // A polymorphic step joins multiple inputs at an unknown layout.
    JoinedInputs,
    Open,
    Source(Origin),
    List(Container, Rc<ColumnPlan>),
    Opt(Rc<ColumnPlan>),
    OptionalField(Rc<ColumnPlan>),
    Tuple(Rc<[ColumnPlan]>),
    Record(Rc<[(String, ColumnPlan)]>),
}

// Only this subset can cross standard-library images. A binding name
// belongs to the immutable body. Its actual callback and any nominal
// identity in the returned row always belong to the importing driver.
pub(in super::super::super) enum PortableColumns {
    ScalarList,
    CallbackList(String),
    ScalarReply,
    UnitReply,
}

impl PortableColumns {
    pub fn bind(&self) -> ColumnPlan {
        use ColumnPlan::*;
        match self {
            Self::ScalarList => List(Container::List, Rc::new(Fixed(RowShape::Leaf))),
            Self::CallbackList(name) => List(
                Container::List,
                Rc::new(Source(Origin::Reply(name.clone()))),
            ),
            Self::ScalarReply => Fixed(RowShape::Leaf),
            Self::UnitReply => Fixed(RowShape::Unit),
        }
    }
}

fn joined_inputs(ty: &Ty) -> bool {
    match ty {
        Ty::Output(inputs, lower) => {
            inputs.len() > 1 || !inputs.is_empty() && *lower != Bound::NEVER
        }
        Ty::Enum(_, child) => joined_inputs(child),
        Ty::Product(fields, _) => fields.values().any(joined_inputs),
        Ty::Union(_) => true,
        _ => false,
    }
}

// ColumnOrigins.checked_iff. All incoming lower bounds must supply
// the same variable and at least one occurrence must reach this leaf.
pub(super) fn layout_input(vars: &[Id], lower: Bound) -> Option<Id> {
    let (&first, rest) = vars.split_first()?;
    (lower == Bound::NEVER && rest.iter().all(|&id| id == first)).then_some(first)
}

impl AnyPosition {
    fn fold_slots(&self) -> bool {
        match self {
            Self::Alternatives(_) => true,
            Self::OptionPayload { payload, .. } => payload.fold_slots(),
            Self::ProductFields { paths, .. } => paths.iter().all(|p| p.position.fold_slots()),
            Self::Item | Self::ListElement { .. } => false,
        }
    }
}

impl ColumnPlan {
    pub fn portable(&self) -> Option<PortableColumns> {
        use PortableColumns::*;
        match self {
            Self::List(_, row) => match &**row {
                Self::Fixed(RowShape::Leaf) | Self::Scalar(_) => Some(ScalarList),
                Self::Source(Origin::Reply(name)) => Some(CallbackList(name.clone())),
                _ => None,
            },
            Self::Fixed(RowShape::Leaf) => Some(ScalarReply),
            Self::Fixed(RowShape::Unit) => Some(UnitReply),
            _ => None,
        }
    }

    pub fn list_position(
        &self,
        item: Option<&AnyPosition>,
        shape: Option<&RowShape>,
        capture: &dyn Fn(&str) -> Option<ItemCenter<RowShape>>,
        reply: impl Fn(&str) -> Option<AnyPosition>,
    ) -> Option<AnyPosition> {
        let Self::List(_, row) = self else {
            return None;
        };
        match &**row {
            Self::Source(Origin::Reply(name)) => reply(name),
            plan => plan.reply_position(item, shape, capture),
        }
    }

    pub fn reply_position(
        &self,
        item: Option<&AnyPosition>,
        shape: Option<&RowShape>,
        capture: &dyn Fn(&str) -> Option<ItemCenter<RowShape>>,
    ) -> Option<AnyPosition> {
        match self {
            Self::Dynamic(top) => Some(top.clone()),
            Self::Mapper(m, origins) => m.position(origins, item, shape, capture),
            Self::Source(Origin::Item) => item.cloned(),
            Self::List(..) | Self::Tuple(_) | Self::Record(_) => {
                Rc::new(self.specialize(item?)?).position()
            }
            _ => None,
        }
    }

    // Reuse the solved layout tree of the wrapper. Only the argument
    // leaf is supplied by a later application. Keep precise bounds of
    // the other leaves for checks on any subsequent mutable copy.
    fn specialize(&self, item: &AnyPosition) -> Option<ItemCenter> {
        Some(match self {
            Self::Source(Origin::Item) => item.center()?,
            Self::Scalar(b) => ItemCenter::Fixed(*b),
            Self::Fixed(RowShape::Unit) => ItemCenter::Fixed(Bound::UNIT),
            Self::List(kind, row) if !kind.numeric() => {
                ItemCenter::List(*kind, Rc::new(row.specialize(item)?))
            }
            Self::Tuple(fields) => ItemCenter::Product(
                fields
                    .iter()
                    .enumerate()
                    .map(|(i, x)| Some((Field::Index(i), x.specialize(item)?)))
                    .collect::<Option<_>>()?,
                Default::default(),
            ),
            Self::Record(fields) => ItemCenter::Product(
                fields
                    .iter()
                    .map(|(key, x)| Some((Field::Name(key.clone()), x.specialize(item)?)))
                    .collect::<Option<_>>()?,
                Default::default(),
            ),
            _ => return None,
        })
    }

    pub fn item(&self) -> Option<RowShape> {
        self.closed_item().filter(|shape| *shape != RowShape::Leaf)
    }

    // A known product can still contain a free field. Keep the entire
    // allocation open until the field has a concrete representation.
    pub fn closed_item(&self) -> Option<RowShape> {
        self.captured_item(&|_| None)
    }

    pub fn captured_item(&self, capture: &dyn Fn(&str) -> Option<RowShape>) -> Option<RowShape> {
        let Self::List(_, row) = self else {
            return None;
        };
        let mut open = false;
        let shape = row.resolve(None, capture, &|_| None, &mut open);
        (!open).then_some(shape)
    }

    // Applied probes record one binding for each untyped scalar
    // lane of the active call. Other unresolved origins stay open.
    pub(in super::super) fn applied_row(&self) -> Option<RowShape> {
        let mut open = false;
        let row = self.resolve(None, &|_| Some(RowShape::Leaf), &|_| None, &mut open);
        (!open).then_some(row)
    }

    fn closed(&self) -> Option<RowShape> {
        let mut open = false;
        let shape = self.resolve(None, &|_| None, &|_| None, &mut open);
        (!open).then_some(shape)
    }

    // A unary site carries a solved result or a projection from its
    // captures. A two-stage site carries the accumulator layout
    // instead, which cannot be used as evidence for a returned value.
    pub fn callback_row(&self, capture: &dyn Fn(&str) -> Option<RowShape>) -> Option<RowShape> {
        match self {
            Self::Fixed(row) => Some(row.clone()),
            Self::Source(origin) => origin.resolve(None, capture, &|_| None),
            _ => None,
        }
    }

    pub fn resolve(
        &self,
        item: Option<&RowShape>,
        capture: &dyn Fn(&str) -> Option<RowShape>,
        reply: &dyn Fn(&str) -> Option<RowShape>,
        open: &mut bool,
    ) -> RowShape {
        match self {
            Self::Fixed(shape) => shape.clone(),
            Self::Scalar(_) => RowShape::Leaf,
            Self::List(_, row) => RowShape::List(Rc::new(row.resolve(item, capture, reply, open))),
            Self::Opt(row) => RowShape::Opt(Rc::new(row.resolve(item, capture, reply, open))),
            Self::OptionalField(row) => {
                RowShape::OptionalField(Rc::new(row.resolve(item, capture, reply, open)))
            }
            Self::Tuple(fields) => RowShape::Tuple(
                fields
                    .iter()
                    .map(|x| x.resolve(item, capture, reply, open))
                    .collect(),
            ),
            Self::Record(fields) => RowShape::Record(
                None,
                fields
                    .iter()
                    .map(|(key, x)| (key.clone(), x.resolve(item, capture, reply, open)))
                    .collect(),
            ),
            Self::Source(origin) => origin.resolve(item, capture, reply).unwrap_or_else(|| {
                *open = true;
                RowShape::Leaf
            }),
            Self::Dynamic(_) | Self::Mapper(..) | Self::JoinedInputs | Self::Open => {
                *open = true;
                RowShape::Leaf
            }
        }
    }
}

// Follow the layout of an actual argument without reading a value, even
// when the collection being indexed is empty. The graph has already
// distinguished an element projection from a product field.
#[derive(Clone, Hash, PartialEq, Eq)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(in super::super::super) enum Origin {
    Item,
    Binding(String),
    Reply(String),
    Element(Rc<Origin>),
    Field(Rc<Origin>, product::Field),
}

impl Origin {
    fn captured(&self) -> bool {
        match self {
            Self::Binding(_) => true,
            Self::Element(parent) | Self::Field(parent, _) => parent.captured(),
            Self::Item | Self::Reply(_) => false,
        }
    }
}

#[derive(Clone, Copy)]
enum Projection {
    Element { result: Id, indexed: bool },
    Position { index: usize, result: Id },
}

// A pending Index or numeric selection can acquire its receiver shape
// at a later application. A fold already supplies its own item. Its
// element is a path but must not count as a second free input.
#[derive(Default)]
struct Projections {
    edges: PortMap<Vec<Projection>>,
    selects: bool,
}

fn projections(g: &Graph) -> Projections {
    let mut plan = Projections::default();
    let mut remaining = TREE_LIMIT;
    let elements = g.elements.iter().filter_map(|(input, key, output)| {
        if key.as_ref().is_some_and(|k| k.declaration.is_some()) {
            return None;
        }
        Some((
            *input,
            Projection::Element {
                result: *output,
                indexed: key.is_some(),
            },
        ))
    });
    let positions = g.positions.iter().map(|p| {
        (
            p.input,
            Projection::Position {
                index: p.index,
                result: p.result,
            },
        )
    });
    for (input, output) in elements.chain(positions) {
        if remaining == 0 {
            break;
        }
        plan.selects |= !matches!(output, Projection::Element { indexed: false, .. });
        g.receiver_evidence(g.value_root(input), |id| {
            if remaining > 0 {
                remaining -= 1;
                plan.edges.entry(id).or_default().push(output);
            }
        });
    }
    plan
}

#[derive(Default)]
pub(super) struct SelectionInputs {
    pub(super) labels: PortMap<Id>,
    pub(super) captures: PortSet,
}

struct Inputs<'a> {
    edges: &'a std::cell::OnceCell<Projections>,
    leaves: PortMap<Origin>,
    projected: Vec<Id>,
    seen: PortSet,
}

impl Inputs<'_> {
    // Repeated reads of the same coordinate can use separate ports.
    // They have a single layout at this application. Identify them
    // by the entire path from the item or binding.
    fn selection(&self, g: &Graph, captured: bool) -> SelectionInputs {
        let mut names = rustc_hash::FxHashMap::default();
        let labels = self
            .projected
            .iter()
            .map(|&id| {
                let label = *names.entry(&self.leaves[&id]).or_insert(id);
                (id, label)
            })
            .collect();
        let mut captures = PortSet::default();
        if captured {
            for (&id, path) in &self.leaves {
                let p = &g.ports[id];
                if !p.before.is_empty()
                    && !p.annotated
                    && p.lower == Bound::NEVER
                    && path.captured()
                {
                    captures.insert(id);
                }
            }
        }
        SelectionInputs { labels, captures }
    }

    fn add(&mut self, g: &Graph, id: Id, source: Origin, selected: bool, depth: usize) {
        if depth > 128 || self.seen.len() >= TREE_LIMIT || !self.seen.insert(id) {
            return;
        }
        // A selection can already have a structural demand. For
        // n.0.k the open input then lives at k, not at n.0.
        if let Some(&element) = g.lists.get(&id) {
            self.add(
                g,
                element,
                Origin::Element(Rc::new(source)),
                selected,
                depth + 1,
            );
        } else if let Some(fields) = g.products.get(&id) {
            let parent = Rc::new(source);
            for (key, &field) in fields {
                self.add(
                    g,
                    field,
                    Origin::Field(parent.clone(), key.clone()),
                    selected,
                    depth + 1,
                );
            }
        } else if let Some(arrow) = g.ports[id].arrow {
            if let Origin::Binding(name) = source {
                self.add(g, arrow.output, Origin::Reply(name), false, depth + 1);
            }
        } else if g.leaf(id) {
            let root = g.value_root(id);
            if let Some(outputs) = self.edges.get_or_init(|| projections(g)).edges.get(&root) {
                let parent = Rc::new(source.clone());
                for &output in outputs {
                    let (field, origin, indexed) = match output {
                        Projection::Element { result, indexed } => {
                            (result, Origin::Element(parent.clone()), indexed)
                        }
                        Projection::Position { index, result } => (
                            result,
                            Origin::Field(parent.clone(), product::Field::Index(index)),
                            true,
                        ),
                    };
                    self.add(g, field, origin, indexed, depth + 1);
                }
            }
            if selected && !g.ports[id].annotated && g.ports[root].lower == Bound::NEVER {
                self.projected.push(root);
            }
            self.leaves.entry(root).or_insert(source);
        }
    }
}

fn unbind(env: &mut HashMap<String, Id>, pattern: &Node) {
    let Ok(names) = binders::names(pattern) else {
        env.clear();
        return;
    };
    for name in names {
        env.remove(&name);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    Value,
    Applied,
    Cell,
    Reply,
    Captured,
    CapturedStep,
}

#[derive(Clone)]
pub(in super::super) struct Site {
    pub(in super::super) node: Node,
    pub(in super::super) input: Id,
    item: Option<Id>,
    bindings: Option<Rc<HashMap<String, Id>>>,
    target: Target,
}

impl Site {
    // A mapper supplies one result. A fold can instead have a list
    // accumulator. Neither an ordinary empty literal nor a cell is a step.
    fn step_item(&self, g: &Graph) -> Option<Id> {
        match self.target {
            Target::Reply | Target::Captured => Some(self.input),
            Target::Cell => g.lists.get(&self.input).copied(),
            Target::Value | Target::CapturedStep if self.item.is_some() => {
                g.lists.get(&self.input).copied()
            }
            _ => None,
        }
    }
}

impl Graph {
    pub(in super::super) fn discard_empty_sites(&mut self, value: Id) {
        while self.column_sites.last().is_some_and(|site| {
            site.input == value && site.item.is_none() && site.target == Target::Value
        }) {
            self.column_sites.pop();
        }
    }

    pub(in super::super) fn column_site(
        &mut self,
        node: &Node,
        input: Id,
        item: Option<Id>,
        bindings: Option<Rc<HashMap<String, Id>>>,
    ) {
        self.column_sites.push(Site {
            node: node.clone(),
            input,
            item,
            bindings,
            target: Target::Value,
        });
    }

    // Keep a local mapper's reply or a local fold step's accumulator
    // at its lexical site. Only the closure knows the layouts of the
    // captured siblings. A step must not replace an ordinary value plan
    // unless we recovered an actual choice from its element.
    pub(in super::super) fn captured_columns<'a>(
        &mut self,
        node: &Node,
        function: Id,
        arity: usize,
        env: &HashMap<String, Id>,
        names: impl Iterator<Item = &'a str>,
    ) {
        let Some(arrow) = self.ports[function].arrow else {
            return;
        };
        let (input, item, target) = match arity {
            1 => (arrow.output, arrow.input, Target::Captured),
            2 => {
                let Some(next) = self.ports[arrow.output].arrow else {
                    return;
                };
                (arrow.input, next.input, Target::CapturedStep)
            }
            _ => return,
        };
        let bindings: HashMap<_, _> = names
            .filter_map(|name| Some((name.to_owned(), *env.get(name)?)))
            .collect();
        self.column_sites.push(Site {
            node: node.clone(),
            input,
            item: Some(item),
            bindings: (!bindings.is_empty()).then(|| Rc::new(bindings)),
            target,
        });
    }

    // The last two arguments of a step are the accumulator and
    // the item. Earlier arguments can already be in the closure.
    pub fn column_domains(&mut self, f: &Definition, mut stage: Id, params: &HashMap<String, Id>) {
        let [earlier @ .., Param::Pattern { node, .. }, item] = f.params.as_slice() else {
            return;
        };
        if self.lists.is_empty()
            && self.product_bounds.is_empty()
            && self.covariant_joins.is_empty()
        {
            return;
        }
        for _ in 0..earlier.len() + usize::from(f.receiver.is_some()) {
            let Some(a) = self.ports[stage].arrow else {
                return;
            };
            stage = a.output;
        }
        let Some(a) = self.ports[stage].arrow else {
            return;
        };
        let Some(b) = self.ports[a.output].arrow else {
            return;
        };
        // On the last arrow, every preceding parameter is a capture
        // when the function is passed as a partially applied mapper.
        if (!self.product_bounds.is_empty() || !self.covariant_joins.is_empty())
            && let Param::Pattern { node, .. } = item
        {
            let mut env = params.clone();
            unbind(&mut env, node);
            self.column_sites.push(Site {
                node: node.clone(),
                input: b.output,
                item: Some(b.input),
                bindings: (!env.is_empty()).then(|| Rc::new(env)),
                target: Target::Captured,
            });
        }
        if self.lists.contains_key(&a.input) || self.products.contains_key(&a.input) {
            let mut env = params.clone();
            unbind(&mut env, node);
            if let Param::Pattern { node, .. } = item {
                unbind(&mut env, node);
            }
            self.column_site(
                node,
                a.input,
                Some(b.input),
                (!env.is_empty()).then(|| Rc::new(env)),
            );
        }
    }

    pub fn column_lambda(
        &mut self,
        n: &Node,
        supplied: usize,
        params: &[(Id, Id)],
        output: Id,
        mut env: HashMap<String, Id>,
    ) {
        // The call to a captured function need not pass it the fold
        // item. An unresolved unary parameter must stay open, even if
        // it shadows a capture that would have supplied a closed shape.
        for p in lambda::parameters(n).skip(supplied + params.len().saturating_sub(2)) {
            match p {
                lambda::Parameter::Name(t) => {
                    env.remove(t.text());
                }
                lambda::Parameter::Pattern(pat) => unbind(&mut env, &pat),
            }
        }
        let bindings = (!env.is_empty()).then(|| Rc::new(env));
        match params {
            [(item, _)] => self.column_sites.push(Site {
                node: n.clone(),
                input: output,
                item: Some(*item),
                bindings,
                target: Target::Reply,
            }),
            [.., (input, _), (item, _)] => self.column_site(n, *input, Some(*item), bindings),
            [] => (),
        }
    }

    // An invariant element center receives records without being a
    // record literal itself. Width preserves only common fields. Accept
    // this layout only if every concrete producer has exactly these keys.
    pub(super) fn fixed_record_sources(&self, id: Id) -> bool {
        let mut witnessed = false;
        let mut agree = true;
        visit(
            id,
            |i| {
                self.product_inputs
                    .get(&i)
                    .map_or(&[], ProductLinks::as_slice)
            },
            |i| {
                if self.open_records.contains(&i)
                    || self.optional.contains_key(&i)
                    || self.sealed_record_views.contains(&i)
                {
                    agree = false;
                }
                if self.provided.contains(&i) {
                    witnessed = true;
                    agree &= self.closed_product(i)
                        && self.products[&i].keys().eq(self.products[&id].keys());
                }
            },
        );
        witnessed && agree
    }

    // The only shape information shared across invocations is the
    // projection from a binding already in scope at allocation time.
    pub fn column_cell(&mut self, head: &Node, input: Id, init: Id, env: &HashMap<String, Id>) {
        self.reference_centers.push(Site {
            node: head.clone(),
            input,
            item: None,
            bindings: (self.lists.contains_key(&init) && !env.is_empty())
                .then(|| Rc::new(env.clone())),
            target: Target::Cell,
        });
    }

    // Later uses can add a key to an unannotated mutable row.
    // Reserve its presence column before allocation, leaving the
    // original weak element and every actual write to the type checker.
    pub(super) fn reserve_fields(&mut self, d: &Driver<'_>, site: Node, probe: &Self, item: Id) {
        if probe.product_inputs.is_empty() {
            return;
        }
        let mut layout = Layout {
            empty: None,
            inputs: PortMap::default(),
            d,
            site: &site,
            budget: TREE_LIMIT,
            lists: false,
            item: false,
            uses_item: false,
            target: Target::Cell,
        };
        if let Some(row) = layout.plan(probe, item, 0).and_then(|plan| plan.closed())
            && has_optional_field(&row)
        {
            self.reference_centers.retain(|s| s.node != site);
            self.column_plans.push((
                site,
                ColumnPlan::List(Container::List, Rc::new(ColumnPlan::Fixed(row))),
            ));
        }
    }

    // FoldBounds.fits_iff. The seed supplies only one lower bound on
    // the step domain. A closed join determines the tagged slots now.
    // Open joins must wait for the actual arguments of the wrapper.
    fn accumulator_plan(&self, id: Id) -> Option<ColumnPlan> {
        let types = self.selection_types(&[id])?;
        let ty = types.first()?;
        if !self.product_bounds.is_empty()
            && let Some(center) = ItemCenter::read(ty, None, self.option_owner)
            && let Some(top) = Rc::new(center).position()
            && top.fold_slots()
        {
            return Some(ColumnPlan::Dynamic(top));
        }
        (!self.covariant_joins.is_empty() && joined_inputs(ty)).then_some(ColumnPlan::JoinedInputs)
    }

    pub fn resolve_column_plans(&mut self, d: &Driver<'_>) {
        let cells = std::mem::take(&mut self.reference_centers);
        let sites = std::mem::take(&mut self.column_sites);
        if sites.is_empty() && cells.is_empty() {
            return;
        }
        let dynamic = if self.has_top {
            self.top_paths_from(sites.iter().filter_map(|s| s.step_item(self)), true)
        } else {
            PortSet::default()
        };
        let tagged =
            self.stored_paths(sites.iter().chain(&cells).filter_map(|s| s.step_item(self)));
        let mut stored = PortMap::default();
        let mut replies = rustc_hash::FxHashMap::default();
        let mut accumulators = PortMap::default();
        let edges = std::cell::OnceCell::new();
        for node in sites.into_iter().chain(cells) {
            let projection = node.step_item(self);
            let Site {
                node: site,
                input: id,
                item,
                bindings,
                target,
            } = node;
            if target == Target::Value
                && item.is_some()
                && !self.lists.contains_key(&id)
                && (!self.product_bounds.is_empty() || !self.covariant_joins.is_empty())
                && let Some(plan) = accumulators
                    .entry(id)
                    .or_insert_with(|| self.accumulator_plan(id))
                    .clone()
            {
                self.column_plans.push((site, plan));
                continue;
            }
            if !matches!(target, Target::Reply | Target::Captured)
                && !self.lists.contains_key(&id)
                && !self.products.contains_key(&id)
            {
                continue;
            }
            let origins = || {
                let mut inputs = Inputs {
                    edges: &edges,
                    leaves: PortMap::default(),
                    projected: Vec::new(),
                    seen: PortSet::default(),
                };
                if let Some(id) = item {
                    inputs.add(self, id, Origin::Item, !self.leaf(id), 0);
                }
                if let Some(bindings) = &bindings {
                    let mut keys: Vec<_> = bindings.iter().collect();
                    keys.sort_unstable_by_key(|(name, _)| *name);
                    for (name, &id) in keys {
                        inputs.add(self, id, Origin::Binding(name.clone()), false, 0);
                    }
                }
                inputs
            };
            let mut names = std::cell::OnceCell::new();
            // A nested product union can need a tag at just one field.
            // Preserve its projections through a callback returning a
            // list or an option, even when no field was declared any.
            let position = projection.and_then(|port| {
                if tagged.contains(&port)
                    && let Some(top) = stored
                        .entry(port)
                        .or_insert_with(|| self.stored_position(port))
                        .clone()
                    && !top.whole_item()
                {
                    return Some(mapper::Selection::Solved(top));
                }
                // Cells have their own plans for top and ordinary
                // columns. Only export the stored constructor layout.
                if target == Target::Cell {
                    return None;
                }
                if self.ports[port].top {
                    return Some(mapper::Selection::Solved(AnyPosition::Item));
                }
                if !dynamic.contains(&port)
                    && self.product_bounds.is_empty()
                    && self.covariant_joins.is_empty()
                {
                    return None;
                }
                let captured =
                    matches!(target, Target::Captured | Target::CapturedStep) && bindings.is_some();
                let free = captured
                    || edges.get_or_init(|| projections(self)).selects
                    || item.is_some_and(|i| !self.leaf(i));
                let project = || {
                    let item = item?;
                    mapper::Selection::read(self, item, port, || {
                        if free {
                            names.get_or_init(origins).selection(self, captured)
                        } else {
                            SelectionInputs::default()
                        }
                    })
                };
                if !free {
                    replies.entry((port, item)).or_insert_with(project).clone()
                } else {
                    project()
                }
            });
            if let Some(selection) = position {
                let plan = selection.bind(|| names.take().unwrap_or_else(origins).leaves);
                self.column_plans.push((
                    site,
                    if matches!(target, Target::Reply | Target::Captured) {
                        plan
                    } else {
                        ColumnPlan::List(self.family(id), Rc::new(plan))
                    },
                ));
                continue;
            }
            if matches!(target, Target::Captured | Target::CapturedStep) {
                continue;
            }
            let mut layout = Layout {
                empty: None,
                inputs: names.take().unwrap_or_else(origins).leaves,
                d,
                site: &site,
                budget: TREE_LIMIT,
                lists: false,
                item: item.is_some(),
                uses_item: false,
                target,
            };
            let Some(plan) = layout.plan(self, id, 0) else {
                continue;
            };
            if target == Target::Reply {
                if let Some(shape) = plan.closed() {
                    self.column_plans.push((site, ColumnPlan::Fixed(shape)));
                } else if layout.uses_item
                    || matches!(
                        plan,
                        ColumnPlan::Source(
                            Origin::Binding(_) | Origin::Element(_) | Origin::Field(_, _)
                        )
                    )
                {
                    self.column_plans.push((site, plan));
                }
                continue;
            }
            if !layout.lists {
                continue;
            }
            if let ColumnPlan::List(_, row) = &plan
                && (matches!(**row, ColumnPlan::Open)
                    // A known scalar cell already has its layout. Do not
                    // ask the emitter to rediscover it on its first write.
                    || target == Target::Value && item.is_none() && matches!(**row, ColumnPlan::Fixed(RowShape::Leaf)))
            {
                continue;
            }
            self.column_plans.push((site, plan));
        }
    }
}

fn scalar_row(bound: Bound) -> Option<RowShape> {
    if bound == Bound::UNIT {
        Some(RowShape::Unit)
    } else if !bound.range && !bound.unit && bound != Bound::NEVER {
        Some(RowShape::Leaf)
    } else {
        None
    }
}

// Named functions and structured joins have the same solved type view.
// Only a fully known type can supply a layout without an actual value.
fn projected_row(d: &Driver<'_>, ty: &Ty, depth: usize, left: &mut usize) -> Option<RowShape> {
    projected_value(d, ty, depth, left, None, &|_, _| None)
}

// Parameters of a projected nominal are ordered by its declaration,
// independently of the order in which the fields were constructed.
fn projected_fields(
    name: &str,
    layout: &crate::effect::nominal::syntax::script::attached::Layout,
    mut argument: impl FnMut(usize) -> Option<RowShape>,
) -> Option<RowShape> {
    use crate::effect::nominal::syntax::script::attached::Column;
    if layout.nested() || layout.recursive || layout.positional {
        return None;
    }
    let fields = layout
        .fields
        .as_ref()?
        .iter()
        .map(|(key, column)| {
            let row = match column {
                Column::Parameter(i) => argument(*i)?,
                Column::Fixed(_) => RowShape::Leaf,
            };
            Some((key.clone(), row))
        })
        .collect::<Option<_>>()?;
    Some(RowShape::Record(Some(name.to_owned()), fields))
}

fn projected_value(
    d: &Driver<'_>,
    ty: &Ty,
    depth: usize,
    left: &mut usize,
    site: Option<&Node>,
    resolve: &dyn Fn(&[Id], Bound) -> Option<RowShape>,
) -> Option<RowShape> {
    if depth > 128 || *left == 0 {
        return None;
    }
    *left -= 1;
    Some(match ty {
        Ty::List(_, item, _, _) => RowShape::List(Rc::new(projected_value(
            d,
            item,
            depth + 1,
            left,
            site,
            resolve,
        )?)),
        Ty::Enum(head, item) if head.is_option(d) => RowShape::Opt(Rc::new(projected_value(
            d,
            item,
            depth + 1,
            left,
            site,
            resolve,
        )?)),
        Ty::Enum(head, payload) => match head.owner {
            Nominal::Opaque(name) => opaque_shape(name)?,
            Nominal::Projected(key) => {
                let layout = d.attached.layouts.get(head.name.as_ref())?;
                let site = site?;
                if layout.id != key {
                    return None;
                }
                if layout.arity == 0 {
                    d.record_columns(&head.name, site, left)?
                } else {
                    let Ty::Product(args, _) = &**payload else {
                        return None;
                    };
                    projected_fields(&head.name, layout, |i| {
                        let arg = args.get(&product::Field::Index(i))?;
                        projected_value(d, arg, depth + 1, left, Some(site), resolve)
                    })?
                }
            }
            _ => return None,
        },
        Ty::Product(fields, layout) if product::tuple(fields) && !layout.open => {
            let rows = fields
                .values()
                .map(|ty| projected_value(d, ty, depth + 1, left, site, resolve))
                .collect::<Option<_>>()?;
            RowShape::Tuple(rows)
        }
        Ty::Product(fields, layout) if !layout.open && layout.spread.is_none() => {
            let rows = fields
                .iter()
                .map(|(key, ty)| {
                    let product::Field::Name(name) = key else {
                        return None;
                    };
                    let mut field = projected_value(d, ty, depth + 1, left, site, resolve)?;
                    if layout.optional.contains(key) {
                        field = RowShape::OptionalField(Rc::new(field));
                    }
                    Some((name.clone(), field))
                })
                .collect::<Option<_>>()?;
            RowShape::Record(None, rows)
        }
        Ty::Output(vars, b) => resolve(vars, *b).or_else(|| {
            if vars.is_empty() {
                scalar_row(*b)
            } else {
                None
            }
        })?,
        _ => return None,
    })
}

impl ReturnedSignature {
    // ReturnedLayouts.exact. A curried recursive result carries the same output variables
    // as a direct call. Specialize a returned argument using only
    // the actual input with that origin, including nested products.
    pub(in super::super::super) fn result_slots(
        &self,
        d: &mut Driver<'_>,
        args: &[Data],
        site: &Node,
    ) -> Check<Option<Data>> {
        let mut budget = TREE_LIMIT;
        let shape = match &self.result {
            ReturnedResult::Unprojected => return Ok(None),
            ReturnedResult::Unary(plan) => {
                let [arg] = args else { return Ok(None) };
                let item = row_shape(d, arg, site);
                let mut open = false;
                let shape = plan.resolve(item.as_ref(), &|_| None, &|_| None, &mut open);
                (!open).then_some(shape)
            }
            ReturnedResult::Inferred(result) => {
                projected_value(d, result, 0, &mut budget, Some(site), &|ids, bound| {
                    if bound != Bound::NEVER {
                        return scalar_row(bound);
                    }
                    let offset = self.parameters.len().checked_sub(args.len())?;
                    let mut values = self.parameters[offset..]
                        .iter()
                        .zip(args)
                        .filter_map(|(id, v)| id.filter(|i| ids.contains(i)).map(|_| v));
                    let Some(value) = values.next() else {
                        return Some(RowShape::Leaf);
                    };
                    let row = row_shape(d, value, site)?;
                    values
                        .all(|v| row_shape(d, v, site).as_ref() == Some(&row))
                        .then_some(row)
                })
            }
        };
        #[cfg(test)]
        returned::observe(d, self, args, site, shape.as_ref());
        match shape {
            None | Some(RowShape::Leaf) => Ok(None),
            Some(RowShape::List(row)) if *row == RowShape::Leaf => Ok(None),
            Some(row) => d.item_slots(&row, site).map(Some),
        }
    }
}

impl Scheme {
    pub(in super::super::super) fn callback_row(
        &self,
        d: &Driver<'_>,
        arity: usize,
    ) -> Option<RowShape> {
        self.after_inputs(arity)?.closed_row(d)
    }
}

impl Ty {
    pub(in super::super) fn closed_row(&self, d: &Driver<'_>) -> Option<RowShape> {
        let mut left = TREE_LIMIT;
        projected_row(d, self, 0, &mut left)
    }
}

struct Layout<'a, 'd> {
    d: &'a Driver<'d>,
    site: &'a Node,
    inputs: PortMap<Origin>,
    empty: Option<&'a empty::Requirements>,
    budget: usize,
    lists: bool,
    item: bool,
    uses_item: bool,
    target: Target,
}

impl<'a, 'd> Layout<'a, 'd> {
    fn applied(d: &'a Driver<'d>, site: &'a Node) -> Self {
        Self {
            d,
            site,
            inputs: PortMap::default(),
            empty: None,
            budget: TREE_LIMIT,
            lists: false,
            item: false,
            uses_item: false,
            target: Target::Applied,
        }
    }

    fn plan(&mut self, g: &Graph, id: Id, depth: usize) -> Option<ColumnPlan> {
        self.plan_at(g, id, depth, false)
    }

    // In a sparse record, [] and nil still own a length column even
    // when no row ever contributes a payload. The empty child can then
    // use a leaf. A bare mutable [] must stay open for later demands.
    fn child(&mut self, g: &Graph, id: Id, depth: usize, sparse: bool) -> Option<ColumnPlan> {
        let plan = self.plan_at(g, id, depth, sparse)?;
        if sparse && !g.ports[id].top && matches!(plan, ColumnPlan::Open) {
            Some(ColumnPlan::Fixed(RowShape::Leaf))
        } else {
            Some(plan)
        }
    }

    // Stop at the argument when checking the sources of a wrapper.
    // Invariant list edges can form cycles here. An independent producer
    // such as the other arm of a conditional keeps its own obligations.
    fn forwards_item(&self, g: &Graph, id: Id) -> bool {
        let item = |i| matches!(self.inputs.get(&i), Some(Origin::Item));
        let mut forwarded = false;
        let mut other = false;
        visit(
            g.value_root(id),
            |i| {
                if item(i) {
                    &[]
                } else {
                    g.ports[i].before.as_slice()
                }
            },
            |i| {
                if item(i) {
                    forwarded = true;
                } else {
                    other |= g.ports[i].lower != Bound::NEVER || g.product_bounds.contains_key(&i);
                }
            },
        );
        forwarded && !other
    }

    fn plan_at(&mut self, g: &Graph, id: Id, depth: usize, in_sparse: bool) -> Option<ColumnPlan> {
        use ColumnPlan::*;
        if depth > 128 || self.budget == 0 {
            return None;
        }
        self.budget -= 1;
        let empty_site = self.target == Target::Value && !self.item;
        if let Some(&child) = g.lists.get(&id) {
            self.lists = true;
            let row = self.child(g, child, depth + 1, in_sparse)?;
            return Some(List(g.family(id), Rc::new(row)));
        }
        if let Some(fields) = g.products.get(&id) {
            if !product::tuple(fields) {
                let sparse = self.target == Target::Cell
                    && g.optional.get(&id).is_some_and(|keys| !keys.is_empty())
                    && !g.declared_record_presence.contains_key(&id)
                    && !g.open_records.contains(&id)
                    && !g.sealed_record_views.contains(&id)
                    && g.product_inputs.contains_key(&id);
                if !(sparse
                    || self.empty.is_some()
                    || g.closed_product(id)
                    || (matches!(self.target, Target::Cell | Target::Applied) || empty_site)
                        && g.fixed_record_sources(id))
                {
                    return None;
                }
                let slots = fields
                    .iter()
                    .map(|(key, &child)| {
                        let product::Field::Name(name) = key else {
                            return None;
                        };
                        let mut field = self.plan_at(g, child, depth + 1, in_sparse || sparse)?;
                        if sparse && g.is_optional(id, key) {
                            field = OptionalField(Rc::new(field));
                        }
                        Some((name.clone(), field))
                    })
                    .collect::<Option<_>>()?;
                return Some(Record(slots));
            }
            let slots = fields
                .values()
                .map(|&child| self.plan_at(g, child, depth + 1, in_sparse))
                .collect::<Option<_>>()?;
            return Some(Tuple(slots));
        }
        // A nominal payload contains type arguments, not fields.
        // Resolve only the declaration checked for this occurrence.
        if let Some((head, child)) = g.variants.get(&id) {
            if head.is_option(self.d) {
                let plan = self.child(g, *child, depth + 1, in_sparse)?;
                return Some(Opt(Rc::new(plan)));
            }
            if let Nominal::Opaque(name) = head.owner {
                return opaque_shape(name).map(Fixed);
            }
            let Nominal::Projected(key) = head.owner else {
                return None;
            };
            let layout = self.d.attached.layouts.get(head.name.as_ref())?;
            if layout.id != key {
                return None;
            }
            if self.target == Target::Applied && layout.arity != 0 {
                let args = g.products.get(child)?;
                let row = projected_fields(&head.name, layout, |i| {
                    let slot = args.get(&product::Field::Index(i))?;
                    self.plan(g, *slot, depth + 1)?.applied_row()
                })?;
                return Some(Fixed(row));
            }
            return self
                .d
                .record_columns(&head.name, self.site, &mut self.budget)
                .map(Fixed);
        }
        if !g.leaf(id) {
            return None;
        }
        let mut source = None;
        let mut structured = false;
        let lower = g.receiver_evidence(g.value_root(id), |from| {
            if !g.product_bounds.is_empty() {
                structured |= g.product_bounds.contains_key(&from);
            }
            if source.is_none() {
                source = self.inputs.get(&from);
            }
        });
        // A callback may return the input itself inside a fresh product
        // or sequence. Its layout then follows the supplied item, even
        // if the input currently has several structural lower bounds.
        if self.item
            && structured
            && matches!(source, Some(Origin::Item))
            && self.forwards_item(g, id)
        {
            self.uses_item = true;
            return Some(Source(Origin::Item));
        }
        // §4.7b. A join such as nil | just [x] keeps its structural
        // lower bounds separate. Project the joined type, never the
        // first concrete arm or a sibling's unconstrained input.
        // EmptyColumns.reinstantiate. A bare [] can reuse a closed
        // layout inferred at this occurrence. A fold step can still
        // receive other rows and must retain its input dependencies.
        if structured && (matches!(self.target, Target::Reply | Target::Applied) || empty_site) {
            let types = g.selection_types(&[id])?;
            let ty = types.first()?;
            if self.target == Target::Applied {
                return projected_value(
                    self.d,
                    ty,
                    depth,
                    &mut self.budget,
                    Some(self.site),
                    &|_, b| (b == Bound::NEVER).then_some(RowShape::Leaf),
                )
                .map(Fixed);
            }
            return projected_row(self.d, ty, depth, &mut self.budget).map(Fixed);
        }
        // The scalar bound is only one alternative of a mixed item.
        // A packed scalar layout would discard every product branch.
        if structured && self.target == Target::Value && lower != Bound::NEVER {
            return None;
        }
        let upper = g.ports[id].upper;
        if let Some(empty) = self.empty
            && lower == Bound::NEVER
            && upper.is_none()
            && !g.ports[id].top
        {
            return empty.projection(self, g, id, depth);
        }
        if self.item && lower != Bound::NEVER && scalar_row(lower) == Some(RowShape::Leaf) {
            return Some(Scalar(lower));
        }
        if self.target == Target::Reply && (lower != Bound::NEVER || upper.is_some()) {
            return scalar_row(if lower == Bound::NEVER { upper? } else { lower }).map(Fixed);
        }
        Some(if lower == Bound::UNIT || upper == Some(Bound::UNIT) {
            Fixed(RowShape::Unit)
        } else if lower != Bound::NEVER || upper.is_some() {
            Fixed(RowShape::Leaf)
        } else if let Some(origin) = source {
            self.uses_item |= matches!(origin, Origin::Item);
            Source(origin.clone())
        } else {
            Open
        })
    }
}

impl Graph {
    // The return ports already include this call's argument layouts.
    // Resolve projected joins before freezing a row on the back edge.
    pub(in super::super) fn applied_plan(
        &self,
        d: &Driver<'_>,
        out: Id,
        site: &Node,
        leaves: HashMap<String, Id>,
    ) -> Option<ColumnPlan> {
        let mut layout = Layout::applied(d, site);
        layout.inputs = leaves
            .into_iter()
            .map(|(k, i)| (i, Origin::Binding(k)))
            .collect();
        layout.plan(self, out, 0)
    }

    pub(in super::super) fn applied_tree(
        &self,
        d: &Driver<'_>,
        owner: usize,
        out: Id,
        site: &Node,
        path: Option<(&str, &[usize])>,
    ) -> Option<TreePort<'static>> {
        let (head, child) = self.variants.get(&out)?;
        let mut layout = Layout::applied(d, site);
        let mut shape = |i| {
            // Unknown leaves are solved by the first real value. No
            // callback or runtime comparison is run during this query.
            Some(
                layout
                    .plan(self, i, 0)?
                    .resolve(None, &|_| None, &|_| None, &mut false),
            )
        };
        let args = match head.owner {
            Nominal::Projected(id) | Nominal::Struct { id, unary: false } => {
                let (name, slots) = path?;
                let record = d.attached.layouts.get(name)?;
                if record.id != id {
                    return None;
                }
                let xs = self.products.get(child)?;
                slots
                    .iter()
                    .map(|&i| {
                        let v = *xs.get(&Field::Index(i))?;
                        shape(if record.stores_input(i) {
                            self.ports[v].arrow?.output
                        } else if record.invariant_parameter(i) {
                            *self.lists.get(&v)?
                        } else {
                            v
                        })
                    })
                    .collect::<Option<_>>()?
            }
            Nominal::Enum(i) if i == owner => vec![shape(*child)?],
            Nominal::MultiEnum(i) if i == owner => {
                let xs = self.products.get(child)?;
                (0..xs.len())
                    .map(|i| shape(*xs.get(&Field::Index(i))?))
                    .collect::<Option<_>>()?
            }
            _ => return None,
        };
        Some(TreePort::Applied(TreeFamily::Enum(owner), args))
    }
}
