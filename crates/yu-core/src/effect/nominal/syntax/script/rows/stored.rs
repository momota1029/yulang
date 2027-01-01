//! §4.7. A computed binding has one set of ports for the module. A
//! scheme that uses it carries constraints on those ports across SCCs.
//! Reopening such a scheme still freshens all its other parameters.
mod constant;
mod dictionaries;
pub(super) mod flat;
mod projection;
mod terminal;
pub(in super::super) use dictionaries::Stamp;
#[cfg(test)]
pub(super) use dictionaries::replay;
pub(super) use dictionaries::{Paths, ProjectionScheme};
pub(super) use projection::Exposure;
mod partial;
use super::*;
pub(super) use partial::Prefix;
use std::collections::{BTreeMap, HashSet};
use std::hash::{Hash, Hasher};

// Hold the allocation for the lifetime of the key, including declarations
// with an attached dictionary table that would be expensive to compare.
struct Identity<T>(Arc<T>);

impl<T> PartialEq for Identity<T> {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl<T> Eq for Identity<T> {}

impl<T> Hash for Identity<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Arc::as_ptr(&self.0).hash(state);
    }
}

type Resolved = HashMap<*const Scheme, Arc<Scheme>>;

#[derive(Default)]
pub(in super::super) struct Store {
    #[cfg(test)]
    pub(in super::super) constant_hits: usize,
    bindings: HashMap<usize, Arc<Scheme>>,
    pub(in super::super) values: HashMap<String, Arc<Scheme>>,
    // A top-level mutable sequence shares only its invariant argument
    // with the initializer. Reads of that location reopen this slot.
    pub(super) cell_items: rustc_hash::FxHashMap<Node, (Slot, Container)>,
    // The next unvisited root of the linked cell layout pass.
    pub(super) cells_until: usize,
    pending: Option<(Node, Vec<String>, Arc<Scheme>)>,
    slots: Option<dictionaries::Pending>,
    prefixes: HashMap<partial::PrefixKey, partial::CachedPrefix>,
    interfaces: HashMap<flat::Interface, Arc<Scheme>>,
    uses: Vec<Arc<Scheme>>,
    resolved: Resolved,
    terminal: Option<Box<terminal::Solved>>,
    index_visible: bool,
}

impl Data {
    fn stored_key(&self) -> Option<usize> {
        match self {
            Self::Restricted(key, _) => Some(*key),
            Self::Handler(_, Some(bound)) => bound.weak,
            _ => None,
        }
    }

    fn stored_view_key(&self) -> Option<usize> {
        match self {
            Self::Callback(cb) if cb.neutral_stored_view() => cb.callee.stored_view_key(),
            value => value.stored_key(),
        }
    }
}

// Both the early prefix lookup and the regular bind path must publish
// the same representative for a fresh, first-order scheme.
fn intern(interfaces: &mut HashMap<flat::Interface, Arc<Scheme>>, s: &mut Arc<Scheme>) -> bool {
    let Some(interface) = flat::Interface::read(s) else {
        return false;
    };
    *s = interfaces
        .entry(interface)
        .or_insert_with(|| s.clone())
        .clone();
    true
}

impl Store {
    pub(super) fn quote(&self, item: &Node) -> Option<(&String, &Arc<Scheme>)> {
        let (site, names, s) = self.pending.as_ref()?;
        let [name] = names.as_slice() else {
            return None;
        };
        if site != item || s.elements.is_empty() {
            return None;
        }
        flat::Interface::read(s)?;
        Some((name, s))
    }

    pub(super) fn reuse_quote(&mut self, item: &Node, name: String, scheme: Arc<Scheme>) {
        self.pending = Some((item.clone(), vec![name], scheme));
    }

    pub(in super::super) fn active(&self) -> bool {
        !self.bindings.is_empty()
    }

    pub(super) fn initializer(&mut self, item: &Node, names: Vec<String>, scheme: Scheme) {
        if item.kind() == K::BindingStatement && matches!(scheme.ty, Ty::Arrow(..)) {
            self.pending = Some((item.clone(), names, Arc::new(scheme)));
        } else if scheme.captures.is_some() {
            self.uses.push(Arc::new(scheme));
        }
    }

    pub(in super::super) fn bind(
        &mut self,
        node: &Node,
        value: &Data,
        groups: &weak::Groups,
        view: bool,
    ) {
        self.bind_slots(node, value);
        if self.pending.as_ref().is_none_or(|(site, ..)| site != node) {
            return;
        }
        let (_, names, mut scheme) = self.pending.take().unwrap();
        // The view belongs to this binding name; the original weak
        // position remains inside its runtime conversion. Reuse its key
        // for late solving, without replacing a previously stored scheme.
        if view {
            if let Some(key) = value.stored_view_key()
                && !self.bindings.contains_key(&key)
                && groups.mode(key) == crate::inference::Instantiation::Shared
            {
                Arc::get_mut(&mut scheme)
                    .expect("unique weak initializer")
                    .stored = Some(key);
                self.bindings.insert(key, scheme.clone());
            }
            self.note(&scheme);
            for name in names {
                self.values.insert(name, scheme.clone());
            }
            return;
        }
        if value.stored_key().is_none() && !names.is_empty() {
            self.note(&scheme);
            for name in names {
                self.values.insert(name, scheme.clone());
            }
            return;
        }
        if let Some(key) = value.stored_key()
            && !self.bindings.contains_key(&key)
        {
            if groups.mode(key) == crate::inference::Instantiation::Shared {
                // Only fresh value prefixes can have another owner here.
                Arc::get_mut(&mut scheme)
                    .expect("unique weak initializer")
                    .stored = Some(key);
            } else if Arc::strong_count(&scheme) == 1 {
                // A prefix already retained by the application cache has a
                // stable identity. Only index newly solved, unshared inputs.
                intern(&mut self.interfaces, &mut scheme);
            }
            if scheme.stored.is_some() || scheme.captures.is_some() {
                self.uses.push(scheme.clone());
            }
            self.bindings.insert(key, scheme);
        } else if scheme.captures.is_some() {
            self.uses.push(scheme);
        }
    }

    pub(super) fn note(&mut self, scheme: &Arc<Scheme>) {
        if scheme.stored.is_some() || scheme.captures.is_some() {
            self.uses.push(scheme.clone());
        }
    }

    pub(super) fn binding(&self, value: &Data) -> Option<&Arc<Scheme>> {
        self.bindings.get(&value.stored_key()?)
    }
}

impl Driver<'_> {
    // Include unused declarations and closed roots. A consumer may
    // constrain a producer that was visited much earlier in the file.
    pub(in super::super) fn finish_stored(
        &mut self,
        site: &Node,
        public: &exports::Public,
    ) -> Check<()> {
        self.stored.index_visible = self.attached.index_method("index", site);
        if self.stored.uses.is_empty() {
            return Ok(());
        }
        let wanted: HashSet<_> = public
            .iter()
            .filter_map(|(_, v)| v.as_ref().map(Arc::as_ptr))
            .collect();
        let early = self.stored.terminal.take();
        // WeakTail.same. Uses are append-only. The only possible
        // additions here are late declaration checks or exports.
        if early
            .as_ref()
            .is_some_and(|s| s.unchanged(self.stored.uses.len(), &wanted))
        {
            return Ok(());
        }
        let mut latest = early.as_ref().map(|_| terminal::Selections::default());
        self.stored.resolved = self.stored.solve(site, &wanted, self, latest.as_mut())?;
        if let (Some(early), Some(latest)) = (early, latest)
            && !early.agrees(&latest)
        {
            return Err(inconsistent(site));
        }
        Ok(())
    }
}

impl Store {
    fn solve(
        &self,
        site: &Node,
        wanted: &HashSet<*const Scheme>,
        d: &Driver<'_>,
        selections: Option<&mut terminal::Selections>,
    ) -> Check<Resolved> {
        let mut resolved = Resolved::new();
        let mut g = Graph::with_outputs(&d.attached, &d.effects.catalog);
        let mut slots = Vec::new();
        let mut exports = Vec::new();
        let mut weak_ops = Vec::new();
        let mut weak_elements = Vec::new();
        let mut weak_displays = Vec::new();
        for s in &self.uses {
            let ops = g.operators.len();
            let elements = g.elements.len();
            let displays = g.displays.len();
            // Only the obligations of a closed expression escape.
            // Its result is consumed in the original graph.
            if !wanted.contains(&Arc::as_ptr(s))
                && !matches!(s.ty, Ty::Arrow(..))
                && s.orders.is_empty()
                && s.arithmetic.is_empty()
                && s.elements.is_empty()
                && s.displays.is_empty()
                && !matches!(s.template.as_deref(), Some(Template::Positions(_)))
                && let Some(captures) = &s.captures
            {
                captures.open(
                    &mut g,
                    &mut Instance {
                        preserve_boundary: true,
                        ..Instance::default()
                    },
                );
                continue;
            }
            let root = s.open(&mut g, true, None);
            g.projections.push(root);
            if s.stored.is_none()
                && g.operators[ops..].iter().any(|d| d.2 == Arithmetic::Eq)
                && !g.is_arrow(root)
                && !g.product_has_callable_field(root)
            {
                // A comparison can mention a shared list or option with
                // an unknown argument even when its own result is bool.
                // Give later uses the whole module to supply this evidence.
                weak_ops.extend(
                    g.operators[ops..]
                        .iter()
                        .copied()
                        .filter(|d| d.2 == Arithmetic::Eq),
                );
            }
            if let Some(owner) = s.stored {
                weak_ops.extend_from_slice(&g.operators[ops..]);
                let inputs: Vec<_> = g.elements[elements..]
                    .iter()
                    .filter_map(|(source, key, item)| {
                        let selector = key.as_ref()?;
                        g.weak_input(*source, selector)?;
                        Some(((selector.role_id(), *item), None))
                    })
                    .collect();
                if !inputs.is_empty() {
                    let table = g.weak_unary.get_or_insert_default();
                    table.keys.extend(inputs);
                    table.declared(&s.ty, owner, &g.shared);
                }
                if selections.is_some() && !s.elements.is_empty() {
                    let first = weak_elements.len();
                    // Scheme::open emits one demand per original slot.
                    // Keep holes, even if some demands solve earlier.
                    debug_assert_eq!(s.elements.len(), g.elements.len() - elements);
                    slots.push((Arc::as_ptr(s), first..first + s.elements.len()));
                }
                weak_elements.extend_from_slice(&g.elements[elements..]);
                weak_displays.extend_from_slice(&g.displays[displays..]);
            }
            if wanted.contains(&Arc::as_ptr(s)) {
                // Each SCC already grouped its own demands. Share their
                // bounds, but export only the roles of this declaration.
                exports.push((
                    s,
                    root,
                    g.operators[ops..].to_vec(),
                    g.elements[elements..].to_vec(),
                    g.displays[displays..].to_vec(),
                ));
            }
        }
        g.weak_operators
            .extend(weak_ops.iter().map(|&(receiver, _, _)| receiver));
        match g.solve_captured(d) {
            Some(false) => return Err(inconsistent(site)),
            None => return Ok(resolved),
            Some(true) => (),
        }
        g.check_limits(site)?;
        // The closed projection has no additional formal parameters.
        // Each wrapper still introduces its own negative leaves.
        g.close_shared();
        let operators: HashSet<_> = std::mem::take(&mut g.operators)
            .into_iter()
            .map(|(id, _, _)| id)
            .collect();
        let elements: HashSet<_> = std::mem::take(&mut g.elements).into_iter().collect();
        // §6.3. A dictionary on a weak variable must be fixed by
        // module end, even if the binding is private.
        if let Some((_, _, op)) = weak_ops.iter().find(|(id, _, _)| operators.contains(id)) {
            return Err(error(site, Cause::Ambiguous(op.role().into())));
        }
        if let Some((_, key, _)) = weak_elements.iter().find(|d| elements.contains(d)) {
            let role = key.as_ref().map_or("Fold", |k| {
                k.declaration.as_ref().map_or("Index", |d| d.name.as_str())
            });
            return Err(error(site, Cause::Ambiguous(role.into())));
        }
        if let Err(role) = g.resolve_weak_displays(&weak_displays) {
            return Err(error(site, Cause::Ambiguous(role.role().into())));
        }
        if let (Some(out), Some(table)) = (selections, g.weak_unary.as_deref()) {
            for (binding, range) in slots {
                terminal::publish(out, binding, &weak_elements[range], &table.keys);
            }
        }
        for (s, root, mut local_ops, mut local_elements, mut displays) in exports {
            local_ops.retain(|(id, _, _)| operators.contains(id));
            local_elements.retain(|d| elements.contains(d));
            g.operators = local_ops;
            g.elements = local_elements;
            if s.stored.is_some() {
                displays.clear();
            }
            g.displays = displays;
            if let Some(mut solved) = g.generalize(root) {
                solved.stored = s.stored;
                resolved.insert(Arc::as_ptr(s), Arc::new(solved));
            }
        }
        Ok(resolved)
    }

    pub(in super::super) fn original<'a>(
        &'a self,
        key: &str,
        value: &'a Data,
    ) -> Option<&'a Arc<Scheme>> {
        self.binding(value)
            .or_else(|| self.values.get(key))
            .or_else(|| value.row_definition()?.inferred.get())
    }

    pub(in super::super) fn public(&self, s: Arc<Scheme>) -> Option<Arc<Scheme>> {
        let public = if s.captures.is_some() || s.stored.is_some() {
            self.resolved.get(&Arc::as_ptr(&s)).cloned()?
        } else {
            s
        };
        // §6.3. Local callers can still supply a list and solve the
        // associated item and its dependent roles. Only a remaining
        // Index requirement needs the role to be visible in the interface.
        if !self.index_visible
            && public
                .elements
                .iter()
                .any(|e| e.key.as_ref().is_some_and(|k| k.declaration.is_none()))
        {
            return None;
        }
        // A primitive order without a selected domain has no §7
        // notation. Keep it in the internal scheme for later callers.
        if !public.orders.is_empty() {
            return None;
        }
        // §7 has no notation for an unresolved ordinal. A use of a
        // weak binding may already have fixed the width at module end.
        if matches!(public.template.as_deref(), Some(Template::Positions(_))) {
            return None;
        }
        Some(public)
    }
}

pub(super) fn inconsistent(site: &Node) -> Diagnostic {
    error(
        site,
        Cause::Branch(crate::recursive::branch::Error::Inconsistent),
    )
}

// IDs are local to a scheme. Pairing one with the runtime's binding key
// distinguishes two evaluations of the same partial application.
pub(super) type Slot = (usize, Id);

#[derive(Debug, Default, Clone)]
pub(super) struct Slots {
    pub values: BTreeMap<Slot, Id>,
    pub demanded: std::collections::BTreeSet<Slot>,
    pub heads: std::collections::BTreeSet<Slot>,
    pub tails: BTreeMap<Slot, Id>,
}

impl Slots {
    pub(super) fn is_empty(&self) -> bool {
        self.values.is_empty() && self.tails.is_empty()
    }
}

impl Graph {
    pub(super) fn shared_value(&mut self, slot: Slot) -> Id {
        if let Some(&id) = self.shared.values.get(&slot) {
            return id;
        }
        let id = self.port();
        self.shared.values.insert(slot, id);
        id
    }
    pub(super) fn shared_tail(&mut self, slot: Slot) -> Id {
        if let Some(&id) = self.shared.tails.get(&slot) {
            return id;
        }
        let id = self.row();
        self.shared.tails.insert(slot, id);
        id
    }
}

impl Instance<'_> {
    pub(super) fn value(&mut self, g: &mut Graph, id: Id) -> Id {
        self.values.intern(id, || match self.stored {
            Some(key) => g.shared_value((key, id)),
            None => g.port(),
        })
    }
    pub(super) fn tail(&mut self, g: &mut Graph, id: Id) -> Id {
        self.tails.intern(id, || match self.stored {
            Some(key) => g.shared_tail((key, id)),
            None => g.row(),
        })
    }
}

// Reopen the definition at a use of a local value. Applied arguments
// are existing ports, including any captured weak slots. Their source
// expressions are never evaluated a second time.
#[derive(Clone)]
pub(super) struct Local {
    pub scheme: Arc<Scheme>,
    // Only a written argument can own a callback conversion. A
    // captured port has no application site.
    pub arguments: Vec<(Id, Option<Id>, Option<Node>)>,
    pub prefix: crate::inference::ValuePrefix,
    pub applied: usize,
    // A source lambda was generalized in its own graph. Its body result
    // is not a function witness merely because its value is one.
    pub lambda_value: bool,
}

impl Local {
    pub fn instantiate(&self, graph: &mut Graph) -> Id {
        self.instantiate_target(graph, None, 0).expect_value()
    }

    pub fn instantiate_target(
        &self,
        graph: &mut Graph,
        site: Option<&Node>,
        following: usize,
    ) -> CallTarget {
        // SpineProjection.emit_iff. Captures precede the written prefix
        // and are not counted by 'applied'. Only an immediate call site
        // can extend this prefix beyond the saved arguments.
        let direct = if graph.has_casts() {
            0
        } else {
            self.arguments.len() + following
        };
        let mut f = self.scheme.instantiate_target(graph, site, direct);
        if !self.arguments.is_empty() {
            let pure = graph.row();
            for (value, row, site) in &self.arguments {
                f = graph.apply_stage(f, *value, *row, pure, site.as_ref());
            }
        }
        f
    }
}
