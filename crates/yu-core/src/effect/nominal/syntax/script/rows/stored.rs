//! §4.7. A computed binding has one set of ports for the module. A
//! scheme that uses it carries constraints on those ports across SCCs.
//! Reopening such a scheme still freshens all its other parameters.
use super::*;
use std::collections::{BTreeMap, HashSet};

#[derive(Default)]
pub(in super::super) struct Store {
    bindings: HashMap<usize, Arc<Scheme>>,
    pending: Option<(Node, Scheme)>,
    uses: Vec<Arc<Scheme>>,
    resolved: HashMap<*const Scheme, Arc<Scheme>>,
}

impl Data {
    fn stored_key(&self) -> Option<usize> {
        match self {
            Self::Restricted(key, _) => Some(*key),
            Self::Handler(_, Some(bound)) => bound.weak,
            _ => None,
        }
    }
}

impl Store {
    pub(in super::super) fn active(&self) -> bool {
        !self.bindings.is_empty()
    }

    pub(super) fn initializer(&mut self, item: &Node, scheme: Scheme) {
        if item.kind() == K::BindingStatement && matches!(scheme.ty, Ty::Arrow(..)) {
            self.pending = Some((item.clone(), scheme));
        } else if scheme.captures.is_some() {
            self.uses.push(Arc::new(scheme));
        }
    }

    pub(in super::super) fn bind(&mut self, node: &Node, value: &Data) {
        if self.pending.as_ref().is_none_or(|(site, _)| site != node) {
            return;
        }
        let (_, mut scheme) = self.pending.take().unwrap();
        if let Some(key) = value.stored_key()
            && !self.bindings.contains_key(&key)
        {
            scheme.stored = Some(key);
            let scheme = Arc::new(scheme);
            self.uses.push(scheme.clone());
            self.bindings.insert(key, scheme);
        } else if scheme.captures.is_some() {
            self.uses.push(Arc::new(scheme));
        }
    }

    pub(super) fn note(&mut self, scheme: &Arc<Scheme>) {
        if scheme.captures.is_some() {
            self.uses.push(scheme.clone());
        }
    }

    pub(super) fn binding(&self, value: &Data) -> Option<&Arc<Scheme>> {
        self.bindings.get(&value.stored_key()?)
    }

    // Include unused declarations and closed roots. A consumer may
    // constrain a producer that was visited much earlier in the file.
    pub(in super::super) fn finish(&mut self, site: &Node, public: &[(String, Data)]) -> Check<()> {
        if self.uses.is_empty() {
            return Ok(());
        }
        let wanted: HashSet<_> = public
            .iter()
            .filter_map(|(_, v)| self.original(v).map(Arc::as_ptr))
            .collect();
        let mut g = Graph::default();
        let mut exports = Vec::new();
        let mut weak_ops = Vec::new();
        let mut weak_folds = Vec::new();
        for s in &self.uses {
            let ops = g.operators.len();
            let folds = g.folds.len();
            // Only the obligations of a closed expression escape.
            // Its result is consumed in the original graph.
            if !matches!(s.ty, Ty::Arrow(..))
                && s.arithmetic.is_empty()
                && s.folds.is_empty()
                && let Some(captures) = &s.captures
            {
                captures.open(&mut g, &mut Instance::default());
                continue;
            }
            let root = s.open(&mut g, true);
            g.projections.push(root);
            if s.stored.is_some() {
                weak_ops.extend_from_slice(&g.operators[ops..]);
                weak_folds.extend_from_slice(&g.folds[folds..]);
            }
            if wanted.contains(&Arc::as_ptr(s)) {
                // Each SCC already grouped its own demands. Share their
                // bounds, but export only the roles of this declaration.
                exports.push((
                    s,
                    root,
                    g.operators[ops..].to_vec(),
                    g.folds[folds..].to_vec(),
                ));
            }
        }
        match g.solve() {
            Some(false) => return Err(inconsistent(site)),
            None => return Ok(()),
            Some(true) => (),
        }
        // The closed projection has no additional formal parameters.
        // Each wrapper still introduces its own negative leaves.
        g.shared = Slots::default();
        let operators: HashSet<_> = std::mem::take(&mut g.operators)
            .into_iter()
            .map(|(id, _, _)| id)
            .collect();
        let folds: HashSet<_> = std::mem::take(&mut g.folds).into_iter().collect();
        // §6.3. A dictionary on a weak variable must be fixed by
        // module end, even if the binding is private.
        if let Some((_, _, op)) = weak_ops.iter().find(|(id, _, _)| operators.contains(id)) {
            return Err(error(site, Cause::Ambiguous(op.role().into())));
        }
        if weak_folds.iter().any(|d| folds.contains(d)) {
            return Err(error(site, Cause::Ambiguous("Fold".into())));
        }
        for (s, root, mut local_ops, mut local_folds) in exports {
            local_ops.retain(|(id, _, _)| operators.contains(id));
            local_folds.retain(|d| folds.contains(d));
            g.operators = local_ops;
            g.folds = local_folds;
            if let Some(mut solved) = g.generalize(root) {
                solved.stored = s.stored;
                self.resolved.insert(Arc::as_ptr(s), Arc::new(solved));
            }
        }
        Ok(())
    }

    fn original<'a>(&'a self, value: &'a Data) -> Option<&'a Arc<Scheme>> {
        self.binding(value)
            .or_else(|| value.row_definition()?.inferred.get())
    }

    pub(in super::super) fn public(&self, value: &Data) -> Option<Arc<Scheme>> {
        let s = self.original(value)?;
        if s.captures.is_some() || s.stored.is_some() {
            self.resolved.get(&Arc::as_ptr(s)).cloned()
        } else {
            Some(s.clone())
        }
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
type Slot = (usize, Id);

#[derive(Default, Clone)]
pub(super) struct Slots {
    pub values: BTreeMap<Slot, Id>,
    pub tails: BTreeMap<Slot, Id>,
}

impl Slots {
    pub(super) fn is_empty(&self) -> bool {
        self.values.is_empty() && self.tails.is_empty()
    }
}

impl Graph {
    fn shared_value(&mut self, slot: Slot) -> Id {
        if let Some(&id) = self.shared.values.get(&slot) {
            return id;
        }
        let id = self.port();
        self.shared.values.insert(slot, id);
        id
    }
    fn shared_tail(&mut self, slot: Slot) -> Id {
        if let Some(&id) = self.shared.tails.get(&slot) {
            return id;
        }
        let id = self.row();
        self.shared.tails.insert(slot, id);
        id
    }
}

impl Instance {
    pub(super) fn value(&mut self, g: &mut Graph, id: Id) -> Id {
        *self.values.entry(id).or_insert_with(|| match self.stored {
            Some(key) => g.shared_value((key, id)),
            None => g.port(),
        })
    }
    pub(super) fn tail(&mut self, g: &mut Graph, id: Id) -> Id {
        *self.tails.entry(id).or_insert_with(|| match self.stored {
            Some(key) => g.shared_tail((key, id)),
            None => g.row(),
        })
    }
}

#[derive(Debug)]
pub(super) struct Captures {
    pub values: Vec<(Slot, Id, Ty, Option<Bound>)>,
    pub tails: Vec<(Slot, Id, Option<Grant>, Vec<Atom>)>,
}

impl Captures {
    pub(super) fn open(&self, g: &mut Graph, instance: &mut Instance) {
        // Tie every external variable before reading any edge. A
        // dependency between two stored values can be cyclic.
        for &(slot, local, _, upper) in &self.values {
            let id = g.shared_value(slot);
            instance.values.insert(local, id);
            if let Some(b) = upper {
                g.require(id, b);
            }
        }
        for (slot, local, grant, _) in &self.tails {
            let id = g.shared_tail(*slot);
            instance.tails.insert(*local, id);
            if let Some(grant) = grant {
                g.opened.insert(id, grant.clone());
            }
        }
        for (_, local, ty, _) in &self.values {
            let target = instance.values[local];
            if let Ty::Output(inputs, b) = ty
                && inputs.is_empty()
            {
                g.supply(target, *b);
            } else {
                let source = instance.open(g, ty, true);
                g.flow(source, target);
            }
        }
        for (_, local, _, atoms) in &self.tails {
            instance.open_row(g, atoms, None, instance.tails[local]);
        }
    }
}
