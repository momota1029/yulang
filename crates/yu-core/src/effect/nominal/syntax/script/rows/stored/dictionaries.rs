//! StoredDispatch. A prefix can solve some slots and leave the others
//! open in a bound function, a field or an already supplied callback.
//! Save only the route back to the original slot. Never put a chosen
//! dictionary into a shared scheme or run the initializer again.
use super::*;
use crate::effect::nominal::syntax::expressions::strip;
use std::sync::{OnceLock, Weak};

#[cfg(test)]
pub(in super::super) mod replay;

pub(in super::super) type ProjectionScheme = (Scheme, Vec<Vec<usize>>);
type Edges = Vec<(usize, usize)>;
// Two views can share the start of one list with different lengths.
type Address = (usize, usize);

#[derive(Default, Debug)]
pub(in super::super) struct Paths(OnceLock<Option<Arc<Tree>>>);

pub(super) struct Pending {
    item: Node,
    target: Arc<Paths>,
    sites: HashMap<usize, Rc<Stamp>>,
    projections: Vec<Projection>,
}

struct Projection {
    name: String,
    target: Arc<Paths>,
    // Sparse by raw slot. Projecting n independent binders must not
    // allocate an n-entry renaming vector once per binder.
    slots: BTreeMap<usize, usize>,
}

impl Pending {
    fn new(item: &Node, edges: HashMap<usize, Edges>) -> Self {
        let target = Arc::new(Paths::default());
        let sites = edges
            .into_iter()
            .map(|(i, edges)| {
                (
                    i,
                    Rc::new(Stamp {
                        target: Arc::downgrade(&target),
                        edges,
                    }),
                )
            })
            .collect();
        Self {
            item: item.clone(),
            target,
            sites,
            projections: Vec::new(),
        }
    }

    fn project(&mut self, name: &str, groups: &[Vec<usize>]) -> Arc<Paths> {
        let target = Arc::new(Paths::default());
        let mut slots = BTreeMap::new();
        for (current, group) in groups.iter().enumerate() {
            for &i in group {
                slots.insert(i, current);
            }
        }
        self.projections.push(Projection {
            name: name.into(),
            target: target.clone(),
            slots,
        });
        target
    }

    fn bind(&self, value: &Data, projection: Option<&Projection>) {
        let paths = Tree::read(
            value,
            self,
            projection.map(|p| &p.slots),
            &mut HashMap::new(),
        );
        let target = projection.map_or(&self.target, |p| &p.target);
        #[cfg(test)]
        replay::observed(
            &self.item,
            projection.map(|p| p.name.as_str()),
            value,
            paths.as_deref(),
        );
        let _ = target.0.set(paths);
    }
}

// The same declaration can occur in two different fields. Record the
// actual use, not just the function's name, and keep the target weak.
pub(in super::super::super) struct Stamp {
    target: Weak<Paths>,
    edges: Edges,
}

#[derive(Debug, Default)]
struct Tree {
    // A lambda written in the initializer consumes its slots directly.
    // A partial lambda may instead contain *only* selected children.
    direct: bool,
    slots: Edges,
    children: HashMap<Field, Arc<Tree>>,
}

impl Graph {
    // A stored lambda uses the sites in its own syntax tree. Sharing the
    // prepared plan leaves each lookup free to choose different keys.
    fn register_lambdas(
        &mut self,
        root: &Node,
        groups: &[Vec<usize>],
    ) -> Option<Box<graph::representations::Bindings>> {
        let mut nodes = root
            .descendants()
            .filter(|n| n.kind() == K::LambdaExpression)
            .peekable();
        nodes.peek()?;
        let table = self
            .prepare_dispatch(true)?
            .bind(root, &HashMap::new(), groups)?;
        let plan = Arc::new((*table).clone());
        self.lambda_slots.extend(nodes.map(|n| (n, plan.clone())));
        Some(table)
    }

    pub(in super::super) fn generalize_closure(&mut self, port: Id, node: &Node) -> Option<Scheme> {
        if self.elements.is_empty() {
            return self.generalize(port);
        }
        let mut groups = Vec::new();
        let mut scheme = self.generalize_shared(port, Some(&mut groups))?;
        scheme.dispatch = self.register_lambdas(node, &groups);
        Some(scheme)
    }
}

impl Decisions {
    pub(in super::super::super) fn activate_lambda(&self, lambda: &Node, local: &mut Env) {
        if let Some(plan) = self.lambdas.get(lambda) {
            plan.specialize(0, local);
        }
    }
}

impl Store {
    pub(in super::super) fn project(
        &mut self,
        g: &mut Graph,
        port: Id,
        item: &Node,
        root: &Node,
        name: Option<&str>,
        split: Option<ProjectionScheme>,
    ) -> Option<Scheme> {
        if g.elements.is_empty() {
            return g.generalize(port);
        }
        let (mut s, groups) = if let Some(view) = split {
            view
        } else {
            let mut groups = Vec::new();
            let scheme = g.generalize_shared(port, Some(&mut groups))?;
            (scheme, groups)
        };
        if groups.is_empty() || s.forwarding.is_some() {
            return Some(s);
        }
        if Some(port) != g.initializer
            && let Some(name) = name
        {
            // One RHS evaluation, possibly multiple bindings. Use the
            // original request indices until the actual field is known.
            let count = g.elements.len();
            let held = self.slots.get_or_insert_with(|| {
                let raw: Vec<_> = (0..count).map(|i| vec![i]).collect();
                g.register_lambdas(root, &raw);
                Pending::new(item, g.stored_slots(&raw))
            });
            #[cfg(test)]
            replay::prepared(item, Some(name), g, &groups);
            s.saved = Some(held.project(name, &groups));
            return Some(s);
        }
        s.dispatch = g.register_lambdas(root, &groups);
        if !strip(root)
            .and_then(|n| single(&n))
            .is_ok_and(|n| n.kind() == K::LambdaExpression)
        {
            let edges = g.stored_slots(&groups);
            if !edges.is_empty() || s.dispatch.is_some() {
                let held = Pending::new(item, edges);
                #[cfg(test)]
                replay::prepared(item, None, g, &groups);
                s.saved = Some(held.target.clone());
                self.slots = Some(held);
            }
        }
        Some(s)
    }

    pub(in super::super::super) fn resolve_roles(
        &self,
        env: &Env,
        site: &Node,
        key: Option<&str>,
        v: &mut Data,
    ) -> Option<Rc<HashMap<usize, Base>>> {
        let selected = env.representations.as_ref().and_then(|p| p.for_call(site));
        let mark = self
            .slots
            .as_ref()
            .and_then(|held| held.sites.get(&usize::from(site.text_range().start())));
        if selected.is_none() && mark.is_none() && self.terminal.is_none() {
            return None;
        }
        let old = key
            .and_then(|k| self.values.get(k))
            .or_else(|| self.binding(v));
        let selected = match (self.terminal.as_deref(), old) {
            (Some(early), Some(s)) => early.apply(s, selected),
            _ => selected,
        };
        if selected.is_none() && mark.is_none() {
            return None;
        }
        let Some(tree) = old.and_then(|s| s.saved.as_ref()?.0.get()?.as_ref()) else {
            if let Some(mark) = mark {
                match v.owned_callee() {
                    Data::Partial(p) => Rc::make_mut(p).local.slot_stamp = Some(mark.clone()),
                    Data::Lambda(local, ..) => Rc::make_mut(local).slot_stamp = Some(mark.clone()),
                    _ => (),
                }
            }
            return selected;
        };
        // Composition is indexed once, not searched for every old slot.
        let rename: HashMap<_, _> = mark
            .into_iter()
            .flat_map(|m| m.edges.iter().copied())
            .collect();
        tree.visit(v, &mut HashMap::new(), &mut |edges, local| {
            if let Some(keys) = &selected {
                // StoredDispatch.reopen. A missing key keeps its old slot.
                if let Some(edges) = edges {
                    for &(old, current) in edges {
                        if let Some(&key) = keys.get(&current) {
                            Rc::make_mut(local.role_slots.get_or_insert_with(Default::default))
                                .insert(old, key);
                        }
                    }
                } else {
                    local.role_slots = Some(keys.clone());
                }
            }
            if let Some(mark) = mark {
                // StoredDispatch.rename_entry. A second binding can solve
                // still more slots, including in a captured callback.
                local.slot_stamp = Some(match edges {
                    Some(edges) => Rc::new(Stamp {
                        target: mark.target.clone(),
                        edges: edges
                            .iter()
                            .filter_map(|&(old, i)| Some((old, *rename.get(&i)?)))
                            .collect(),
                    }),
                    None => mark.clone(),
                });
            }
        });
        None
    }

    pub(super) fn bind_slots(&mut self, item: &Node, value: &Data) {
        // A multi-name initializer publishes its projections together
        // after the checked binding view has been applied.
        if let Some(held) = self
            .slots
            .take_if(|h| &h.item == item && h.projections.len() <= 1)
        {
            held.bind(value, held.projections.first());
        }
    }

    pub(in super::super::super) fn bind_projections(&mut self, item: &Node, env: &Env) {
        if let Some(held) = self.slots.take_if(|h| &h.item == item) {
            for projection in &held.projections {
                if let Some(value) = env.names.get(&projection.name) {
                    // StoredDispatch.reopen_projection. The pattern has
                    // already selected the subtree for this binder.
                    held.bind(value, Some(projection));
                }
            }
        }
    }
}

// The value already exists. Traverse shared immutable products once per
// object, retaining only the branches which contain a marked occurrence.
impl Tree {
    fn address(v: &Data) -> Option<Address> {
        Some(match v {
            Data::Lambda(local, ..) => (Rc::as_ptr(local) as usize, 0),
            Data::Partial(p) => (Rc::as_ptr(p) as usize, 0),
            Data::Record(_, xs) => (Rc::as_ptr(xs) as usize, 0),
            Data::Tuple(_) | Data::List(_) => {
                let xs = v.elements();
                (xs.as_ptr() as usize, xs.len())
            }
            _ => return None,
        })
    }

    fn read(
        v: &Data,
        owner: &Pending,
        slots: Option<&BTreeMap<usize, usize>>,
        seen: &mut HashMap<Address, Option<Arc<Self>>>,
    ) -> Option<Arc<Self>> {
        let id = match v {
            Data::Restricted(_, x) | Data::Symbol(_, Some(x)) => {
                return Self::read(x, owner, slots, seen);
            }
            Data::Callback(c) => return Self::read(&c.callee, owner, slots, seen),
            _ => Self::address(v)?,
        };
        if let Some(result) = seen.get(&id) {
            return result.clone();
        }
        let mut node = Self::default();
        let mut child = |field, value: &Data| {
            if let Some(t) = Self::read(value, owner, slots, seen) {
                node.children.insert(field, t);
            }
        };
        match v {
            Data::Partial(_) | Data::Lambda(..) => {
                let local = match v {
                    Data::Partial(p) => &p.local,
                    Data::Lambda(env, ..) => env.as_ref(),
                    _ => unreachable!(),
                };
                if let Some(mark) = &local.slot_stamp
                    && std::ptr::eq(mark.target.as_ptr(), Arc::as_ptr(&owner.target))
                {
                    node.slots = match slots {
                        None => mark.edges.clone(),
                        Some(map) => mark
                            .edges
                            .iter()
                            .filter_map(|&(old, i)| Some((old, *map.get(&i)?)))
                            .collect(),
                    };
                } else if let Data::Lambda(_, n, _) = v
                    && n.ancestors().any(|a| a == owner.item)
                {
                    if let Some(map) = slots {
                        node.slots = map.iter().map(|(&old, &i)| (old, i)).collect();
                    } else {
                        node.direct = true;
                    }
                }
                for (name, value) in &local.names {
                    child(Field::Name(name.clone()), value)
                }
            }
            Data::Record(_, xs) => {
                for (name, value) in xs.iter() {
                    child(Field::Name(name.clone()), value)
                }
            }
            Data::Tuple(_) | Data::List(_) => {
                for (i, value) in v.elements().iter().enumerate() {
                    child(Field::Index(i), value)
                }
            }
            _ => unreachable!(),
        };
        let result = (node.direct || !node.slots.is_empty() || !node.children.is_empty())
            .then(|| Arc::new(node));
        seen.insert(id, result.clone());
        result
    }

    // Reuse a rewritten value only for the same path and the same
    // immutable object. Protection wrappers stay on their own path.
    fn visit(
        self: &Arc<Self>,
        v: &mut Data,
        seen: &mut HashMap<(usize, Address), Data>,
        visit: &mut impl FnMut(Option<&[(usize, usize)]>, &mut Env),
    ) {
        let ptr = match v {
            Data::Restricted(_, x) | Data::Symbol(_, Some(x)) => {
                return self.visit(Rc::make_mut(x), seen, visit);
            }
            Data::Callback(c) => return self.visit(&mut Rc::make_mut(c).callee, seen, visit),
            _ => match Self::address(v) {
                Some(ptr) => ptr,
                None => return,
            },
        };
        let id = (Arc::as_ptr(self) as usize, ptr);
        if let Some(reused) = seen.get(&id) {
            *v = reused.clone();
            return;
        }
        if self.direct || !self.slots.is_empty() {
            let local = match v {
                Data::Partial(p) => &mut Rc::make_mut(p).local,
                Data::Lambda(env, ..) => Rc::make_mut(env),
                _ => unreachable!(),
            };
            visit((!self.direct).then_some(self.slots.as_slice()), local);
        }
        for (path, branch) in &self.children {
            let dst = match (&mut *v, path) {
                (Data::Partial(p), Field::Name(n)) => Rc::make_mut(p).local.names.get_mut(n),
                (Data::Lambda(env, ..), Field::Name(n)) => Rc::make_mut(env).names.get_mut(n),
                (Data::Record(_, xs), Field::Name(n)) => Rc::make_mut(xs).get_mut(n),
                (xs @ (Data::Tuple(_) | Data::List(_)), Field::Index(i)) => {
                    xs.elements_mut().get_mut(*i)
                }
                _ => None,
            };
            if let Some(x) = dst {
                branch.visit(x, seen, visit)
            }
        }
        seen.insert(id, v.clone());
    }
}
