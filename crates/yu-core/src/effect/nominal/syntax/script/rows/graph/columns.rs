//! §3c.1, §4b.1, §4.7. Layouts of empty sequences and fold domains
//! survive the graph that solved them. Only real value flow from the
//! item or a captured binding can specialize a free leaf.
use super::super::super::super::binders;
use super::*;

#[derive(Clone)]
pub(in super::super::super) enum ColumnPlan {
    Fixed(RowShape),
    Open,
    Source(Origin),
    List(Rc<ColumnPlan>),
    Tuple(Rc<[ColumnPlan]>),
}

impl ColumnPlan {
    pub fn item(&self) -> Option<RowShape> {
        self.closed_item().filter(|shape| *shape != RowShape::Leaf)
    }

    // A known product can still contain a free field. Keep the entire
    // allocation open until the field has a concrete representation.
    pub fn closed_item(&self) -> Option<RowShape> {
        let Self::List(row) = self else { return None };
        let mut open = false;
        let shape = row.resolve(None, &|_| None, &mut open);
        (!open).then_some(shape)
    }

    pub fn resolve(
        &self,
        item: Option<&RowShape>,
        capture: &dyn Fn(&str) -> Option<RowShape>,
        open: &mut bool,
    ) -> RowShape {
        match self {
            Self::Fixed(shape) => shape.clone(),
            Self::List(row) => RowShape::List(Rc::new(row.resolve(item, capture, open))),
            Self::Tuple(fields) => RowShape::Tuple(
                fields
                    .iter()
                    .map(|x| x.resolve(item, capture, open))
                    .collect(),
            ),
            Self::Source(origin) => origin.resolve(item, capture).unwrap_or_else(|| {
                *open = true;
                RowShape::Leaf
            }),
            Self::Open => {
                *open = true;
                RowShape::Leaf
            }
        }
    }
}

// Follow the layout of an actual argument without reading a value, even
// when the collection being indexed is empty. The graph has already
// distinguished an element projection from a tuple field.
#[derive(Clone)]
pub(in super::super::super) enum Origin {
    Item,
    Binding(String),
    Element(Rc<Origin>),
    Field(Rc<Origin>, usize),
}

impl Origin {
    fn resolve(
        &self,
        item: Option<&RowShape>,
        capture: &dyn Fn(&str) -> Option<RowShape>,
    ) -> Option<RowShape> {
        match self {
            Self::Item => item.cloned(),
            Self::Binding(name) => capture(name),
            Self::Element(parent) => {
                let RowShape::List(x) = parent.resolve(item, capture)? else {
                    return None;
                };
                Some((*x).clone())
            }
            Self::Field(parent, i) => {
                let RowShape::Tuple(fields) = parent.resolve(item, capture)? else {
                    return None;
                };
                fields.get(*i).cloned()
            }
        }
    }
}

// An unresolved Index or Fold can turn out to use the list dictionary
// at a later application. Only follow it if the actual layout is List.
// A user-defined role with an associated result contributes no edge.
fn projections(g: &Graph) -> PortMap<Vec<Id>> {
    let mut edges = PortMap::<Vec<Id>>::default();
    let mut remaining = TREE_LIMIT;
    for (input, key, output) in &g.elements {
        if key.as_ref().is_some_and(|k| k.declaration.is_some()) {
            continue;
        }
        if remaining == 0 {
            break;
        }
        g.receiver_evidence(g.value_root(*input), |id| {
            if remaining > 0 {
                remaining -= 1;
                edges.entry(id).or_default().push(*output);
            }
        });
    }
    edges
}

struct Inputs<'a> {
    edges: &'a std::cell::OnceCell<PortMap<Vec<Id>>>,
    leaves: PortMap<Origin>,
    seen: PortSet,
}

impl Inputs<'_> {
    fn add(&mut self, g: &Graph, id: Id, source: Origin, depth: usize) {
        if depth > 128 || self.seen.len() >= TREE_LIMIT || !self.seen.insert(id) {
            return;
        }
        if let Some(&element) = g.lists.get(&id) {
            self.add(g, element, Origin::Element(Rc::new(source)), depth + 1);
        } else if let Some(fields) = g.products.get(&id).filter(|xs| product::tuple(xs)) {
            let parent = Rc::new(source);
            for (i, &field) in fields.values().enumerate() {
                self.add(g, field, Origin::Field(parent.clone(), i), depth + 1);
            }
        } else if g.leaf(id) {
            let root = g.value_root(id);
            if let Some(outputs) = self.edges.get_or_init(|| projections(g)).get(&root) {
                let parent = Rc::new(source.clone());
                for &output in outputs {
                    self.add(g, output, Origin::Element(parent.clone()), depth + 1);
                }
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

#[derive(Clone)]
pub(in super::super) struct Site {
    node: Node,
    input: Id,
    item: Option<Id>,
    bindings: Option<Rc<HashMap<String, Id>>>,
}

impl Graph {
    pub(in super::super) fn discard_empty_sites(&mut self, value: Id) {
        while self
            .column_sites
            .last()
            .is_some_and(|site| site.input == value && site.item.is_none())
        {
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
        });
    }

    // The last two arguments of a step are the accumulator and
    // the item. Earlier arguments can already be in the closure.
    pub fn column_domains(&mut self, f: &Definition, mut stage: Id, params: &HashMap<String, Id>) {
        let [earlier @ .., Param::Pattern { node, .. }, item] = f.params.as_slice() else {
            return;
        };
        if self.lists.is_empty() {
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

    pub fn column_lambda(&mut self, n: &Node, params: &[(Id, Id)], mut env: HashMap<String, Id>) {
        let [earlier @ .., (input, _), (item, _)] = params else {
            return;
        };
        for p in lambda::parameters(n).skip(earlier.len()) {
            match p {
                lambda::Parameter::Name(t) => {
                    env.remove(t.text());
                }
                lambda::Parameter::Pattern(pat) => unbind(&mut env, &pat),
            }
        }
        self.column_site(
            n,
            *input,
            Some(*item),
            (!env.is_empty()).then(|| Rc::new(env)),
        );
    }

    pub fn resolve_column_plans(&mut self, d: &Driver<'_>) {
        let cells = std::mem::take(&mut self.reference_centers)
            .into_iter()
            .map(|(node, input)| Site {
                node,
                input,
                item: None,
                bindings: None,
            });
        let sites = std::mem::take(&mut self.column_sites)
            .into_iter()
            .map(|site| (site, false))
            .chain(cells.map(|site| (site, true)));
        let edges = std::cell::OnceCell::new();
        for (
            Site {
                node: site,
                input: id,
                item,
                bindings,
            },
            cell,
        ) in sites
        {
            if !self.lists.contains_key(&id)
                && !self.products.get(&id).is_some_and(|xs| product::tuple(xs))
            {
                continue;
            }
            let mut inputs = Inputs {
                edges: &edges,
                leaves: PortMap::default(),
                seen: PortSet::default(),
            };
            if let Some(id) = item {
                inputs.add(self, id, Origin::Item, 0);
            }
            if let Some(bindings) = &bindings {
                let mut keys: Vec<_> = bindings.iter().collect();
                keys.sort_unstable_by_key(|(name, _)| *name);
                for (name, &id) in keys {
                    inputs.add(self, id, Origin::Binding(name.clone()), 0);
                }
            }
            let mut layout = Layout {
                inputs: inputs.leaves,
                d,
                site: &site,
                budget: TREE_LIMIT,
                lists: false,
            };
            let Some(plan) = layout.plan(self, id, 0) else {
                continue;
            };
            if !layout.lists {
                continue;
            }
            if let ColumnPlan::List(row) = &plan
                && (matches!(**row, ColumnPlan::Open)
                    // A known scalar cell already has its layout. Do not
                    // ask the emitter to rediscover it on its first write.
                    || !cell && item.is_none() && matches!(**row, ColumnPlan::Fixed(RowShape::Leaf)))
            {
                continue;
            }
            self.column_plans.push((site, plan));
        }
    }
}

struct Layout<'a, 'd> {
    d: &'a Driver<'d>,
    site: &'a Node,
    inputs: PortMap<Origin>,
    budget: usize,
    lists: bool,
}

impl Layout<'_, '_> {
    fn plan(&mut self, g: &Graph, id: Id, depth: usize) -> Option<ColumnPlan> {
        use ColumnPlan::*;
        if depth > 128 || self.budget == 0 {
            return None;
        }
        self.budget -= 1;
        if let Some(&child) = g.lists.get(&id) {
            self.lists = true;
            return Some(List(Rc::new(self.plan(g, child, depth + 1)?)));
        }
        if let Some(fields) = g.products.get(&id) {
            if !product::tuple(fields) {
                return None;
            }
            let slots = fields
                .values()
                .map(|&child| self.plan(g, child, depth + 1))
                .collect::<Option<_>>()?;
            return Some(Tuple(slots));
        }
        // A nominal payload contains type arguments, not fields.
        // Resolve only the declaration checked for this occurrence.
        if let Some((head, _)) = g.variants.get(&id) {
            let Nominal::Projected(key) = head.owner else {
                return None;
            };
            let layout = self.d.attached.layouts.get(head.name.as_ref())?;
            if layout.id != key {
                return None;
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
        let lower = g.receiver_evidence(g.value_root(id), |from| {
            if source.is_none() {
                source = self.inputs.get(&from);
            }
        });
        let upper = g.ports[id].upper;
        Some(if lower == Bound::UNIT || upper == Some(Bound::UNIT) {
            Fixed(RowShape::Unit)
        } else if lower != Bound::NEVER || upper.is_some() {
            Fixed(RowShape::Leaf)
        } else if let Some(origin) = source {
            Source(origin.clone())
        } else {
            Open
        })
    }
}
