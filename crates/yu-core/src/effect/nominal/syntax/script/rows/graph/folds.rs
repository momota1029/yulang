//! §6.3. Project the associated output of Fold or Index. Include
//! transitive sharing through those outputs. See Fresh.RoleDemand.order.
use super::*;

#[cfg(test)]
mod report;
use crate::method::demand::{Bounds, Demand, origin_groups};

impl Graph {
    pub(in super::super) fn fold_value(
        &mut self,
        ty: &attached::FoldType,
        params: &[Id],
        provided: bool,
    ) -> Option<Id> {
        use attached::{Column, FoldType};
        let result = match ty {
            FoldType::Column(Column::Parameter(i)) => *params.get(*i)?,
            FoldType::Column(Column::Fixed(base)) => {
                let id = self.port();
                if provided {
                    self.supply(id, Bound::scalar(*base));
                } else {
                    self.require(id, Bound::scalar(*base));
                }
                id
            }
            FoldType::Tuple(types) => {
                let mut fields = Product::new();
                for (i, t) in types.iter().enumerate() {
                    fields.insert(Field::Index(i), self.fold_value(t, params, provided)?);
                }
                let id = self.port();
                self.product(id, fields, provided);
                id
            }
            FoldType::List(inner) => {
                let item = self.fold_value(inner, params, provided)?;
                self.list(item, provided)
            }
        };
        Some(result)
    }

    // The shape witness identifies the dictionary, never the actual ports.
    // Project a fresh demand at this source to preserve width and variance.
    pub(super) fn project_fold(&mut self, source: Id, head: Head, item: Id) -> Option<()> {
        let layout = head.layout.as_ref()?;
        let ty = layout.fold.as_ref()?;
        let params = (0..layout.arity).map(|_| self.port()).collect::<Vec<_>>();
        let slots = params
            .iter()
            .enumerate()
            .map(|(i, &p)| (Field::Index(i), self.nominal_slot(layout, i, p, false)))
            .collect();
        let tuple = self.port();
        self.product(tuple, slots, false);
        let value = self.fold_value(ty, &params, true)?;
        let demand = self.variant(head, tuple, false);
        self.flow(source, demand);
        self.flow(value, item);
        Some(())
    }

    pub(in super::super) fn fold_receiver(
        &mut self,
        name: &str,
        id: usize,
        item: &attached::Item,
        payload: Id,
    ) -> Id {
        let unary = matches!(item, attached::Item::Parameter(_));
        let head = Head {
            owner: Nominal::Struct { id, unary },
            layout: None,
            name: name.into(),
        };
        self.variant(head, payload, true)
    }

    pub(in super::super) fn fold_item(&mut self, source: Id) -> Id {
        let item = self.port();
        self.elements.push((source, None, item));
        item
    }

    // Fresh.Effect.ScriptRows.Fold.principal. The old and new accumulator
    // both reach the next call. The receiver is evaluated before the
    // seed, and only supplying the callback invokes either stage.
    pub(in super::super) fn fold_method(&mut self, source: Id, result: Id) {
        #[cfg(test)]
        let before = report::begin(self, source);
        let item = self.fold_item(source);
        // Expose a known item before decomposing the step. Keep the
        // deferred lookup as well, for instance selection and sharing.
        if let Some(&center) = self.lists.get(&source) {
            self.flow(center, item);
        }
        let seed = self.callable(result);
        let step = self.callable(seed.output);
        let first = self.callable(step.input);
        let last = self.callable(first.output);
        self.flow(seed.input, step.output);
        self.flow(last.output, step.output);
        // FoldBounds.fits_iff. Both the seed and the callback result
        // supply lower bounds before the domain or a use constrains it.
        self.note_branch_join(step.output);
        self.flow(step.output, first.input);
        self.flow(item, last.input);
        // The receiver and seed are outside the loop. The final
        // application may run both stages again for every item.
        self.repeated.insert(step.latent);
        self.include(first.latent, step.latent);
        self.include(last.latent, step.latent);
        #[cfg(test)]
        if let Some(before) = before {
            before.finish(self, source, result, item);
        }
    }
}

// A written requirement binds one dictionary at this exact pair of
// inputs. Reuse its key center for calls with that key. Unrelated
// literal occurrences still have private centers (§6.3).
fn fixed_key(d: &Element) -> Option<(Id, u64, attached::PremiseKey)> {
    let [receiver] = d.inputs.as_slice() else {
        return None;
    };
    let k = d.key.as_ref()?;
    if k.collection || !k.vars.is_empty() {
        return None;
    }
    let role = k.declaration.as_ref()?;
    let key = if let Some(h) = &k.nominal {
        attached::PremiseKey::Nominal(h.layout.as_ref()?.id)
    } else {
        let b = k.lower.scalars.sole_atom()?;
        if k.lower != Bound::scalar(b) {
            return None;
        }
        attached::PremiseKey::Fixed(b)
    };
    Some((*receiver, role.id, key))
}

pub(super) fn group(
    demands: Vec<Element>,
    values: &mut HashMap<Id, Vec<Id>>,
    shared: Option<&mut Vec<Vec<usize>>>,
) -> Option<Vec<Element>> {
    // A single acyclic demand already has the desired representation.
    if let [d] = demands.as_slice() {
        if let Some(shared) = shared {
            shared.push(vec![0]);
        }
        return (!d.inputs.contains(&d.item)
            && !d.key.as_ref().is_some_and(|k| k.vars.contains(&d.item)))
        .then_some(demands);
    }
    // A concrete key adds no variable to the sharing test. Give the
    // two input positions distinct, private centers even in that case.
    use attached::{FOLD, INDEX};
    const ITEM: u64 = 0;
    let variable = |i: Id| 2 * (i as u64);
    let mut centers = HashMap::new();
    for (i, d) in demands.iter().enumerate() {
        if d.key.as_ref().is_some_and(|k| k.explicit)
            && let Some(key) = fixed_key(d)
        {
            centers.insert(key, 4 * i as u64 + 3);
        }
    }
    let requests: Vec<_> = demands
        .iter()
        .enumerate()
        .map(|(index, d)| {
            let arg = |vars: &[Id], pos: u64| Bounds {
                lower: vars.iter().copied().map(variable).collect(),
                ..Bounds::at(4 * index as u64 + 1 + 2 * pos)
            };
            let (role, inputs) = match &d.key {
                None => (FOLD, vec![arg(&d.inputs, 0)]),
                Some(k)
                    if let Some(role) = &k.declaration
                        && role.unary.is_some() =>
                {
                    (role.id, vec![arg(&d.inputs, 0)])
                }
                Some(k) => (k.declaration.as_ref().map_or(INDEX, |role| role.id), {
                    let mut key = arg(&k.vars, 1);
                    if !centers.is_empty()
                        && let Some(id) = fixed_key(d).and_then(|v| centers.get(&v))
                    {
                        key.center = *id;
                    }
                    vec![arg(&d.inputs, 0), key]
                }),
            };
            Demand {
                role,
                inputs,
                outputs: vec![(ITEM, Bounds::at(variable(d.item)))],
            }
        })
        .collect();
    let groups = origin_groups(&requests);
    let mut owners = HashMap::new();
    for (i, group) in groups.iter().enumerate() {
        for &origin in group {
            owners.insert(demands[origin].item, i);
        }
    }
    let item = |i: usize| demands[groups[i][0]].item;
    let alias = |id| owners.get(&id).map_or(id, |&i| item(i));
    for vars in values.values_mut() {
        for v in vars {
            *v = alias(*v);
        }
    }

    // Order the constraints by the items they need. A dependency
    // cycle cannot be generalized by assuming its own output.
    let mut ready = VecDeque::new();
    let mut pending = vec![0; groups.len()];
    let mut children = vec![Vec::new(); groups.len()];
    let mut arguments = Vec::with_capacity(groups.len());
    for (i, group) in groups.iter().enumerate() {
        let mut inputs: Vec<_> = group
            .iter()
            .flat_map(|&j| demands[j].inputs.iter().copied().map(alias))
            .collect();
        inputs.sort_unstable();
        inputs.dedup();
        let mut key = None;
        for &j in group {
            if let Some(k) = &demands[j].key {
                let joined = key.get_or_insert_with(|| IndexKey {
                    collection: k.collection,
                    nominal: k.nominal.clone(),
                    member: k.member.clone(),
                    declaration: k.declaration.clone(),
                    ..IndexKey::default()
                });
                joined.explicit |= k.explicit;
                if joined.member.is_none() {
                    joined.member = k.member.clone();
                }
                joined.consumed.extend_from_slice(&k.consumed);
                joined.vars.extend(k.vars.iter().copied().map(alias));
                joined.rows.extend_from_slice(&k.rows);
                joined.lower = joined.lower.join(k.lower);
            }
        }
        if let Some(k) = &mut key {
            k.vars.sort_unstable();
            k.vars.dedup();
            k.rows.sort_unstable();
            k.rows.dedup();
        }
        for v in inputs.iter().chain(key.iter().flat_map(|k| k.vars.iter())) {
            if let Some(&parent) = owners.get(v) {
                children[parent].push(i);
                pending[i] += 1;
            }
        }
        arguments.push((inputs, key));
        if pending[i] == 0 {
            ready.push_back(i);
        }
    }
    let mut result = Vec::with_capacity(groups.len());
    let mut order = Vec::new();
    while let Some(i) = ready.pop_front() {
        if shared.is_some() {
            order.push(i);
        }
        // The inputs determine sharing. Only afterwards does the
        // associated item acquire all its uses' bounds (RoleDemand.associated).
        let mut upper = None;
        for bound in groups[i].iter().filter_map(|&j| demands[j].upper.as_ref()) {
            match (&mut upper, bound) {
                (None, b) => upper = Some(b.clone()),
                (Some(ItemBound::Scalar(a)), ItemBound::Scalar(b)) => *a = a.meet(*b),
                (Some(ItemBound::Nominal(a)), ItemBound::Nominal(b)) if a.owner == b.owner => (),
                (Some(ItemBound::Views(a)), ItemBound::Views(b)) => a.extend(b.iter().cloned()),
                _ => return None,
            }
        }
        let (inputs, key) = std::mem::take(&mut arguments[i]);
        let lower = groups[i]
            .iter()
            .fold(Bound::NEVER, |b, &j| b.join(demands[j].lower));
        result.push(Element {
            inputs,
            lower,
            receiver: None,
            key,
            item: item(i),
            upper,
        });
        for &j in &children[i] {
            pending[j] -= 1;
            if pending[j] == 0 {
                ready.push_back(j);
            }
        }
    }
    if result.len() != groups.len() {
        return None;
    }
    share_projections(&mut result, values);
    // Preserve the original request indices for dispatch. Reconstructing
    // them from the merged result would lose individual field occurrences.
    if let Some(shared) = shared {
        // Slot IDs in an opened scheme are in prerequisite order.
        let mut groups = groups;
        shared.extend(order.into_iter().map(|i| std::mem::take(&mut groups[i])));
    }
    Some(result)
}

// Keep independent method requirements for different keys. Only the
// projected value is common, by (receiver, parent role, field). Process
// prerequisites first so a shared output can itself be a receiver.
fn share_projections(elements: &mut [Element], values: &mut HashMap<Id, Vec<Id>>) {
    let mut slots = HashMap::new();
    let mut aliases = HashMap::new();
    for element in elements {
        let remap = |ids: &mut Vec<Id>| {
            for id in ids.iter_mut() {
                if let Some(&v) = aliases.get(id) {
                    *id = v;
                }
            }
            ids.sort_unstable();
            ids.dedup();
        };
        if !aliases.is_empty() {
            remap(&mut element.inputs);
            if let Some(k) = &mut element.key {
                remap(&mut k.vars);
            }
        }
        if let Some(key) = &element.key
            && let Some(role) = &key.declaration
            && let Some(projection) = &role.projection
        {
            let slot = slots
                .entry((element.inputs.clone(), element.lower, projection))
                .or_insert(element.item);
            if element.item != *slot {
                aliases.insert(element.item, *slot);
                element.item = *slot;
            }
        }
    }
    if !aliases.is_empty() {
        for ids in values.values_mut() {
            for id in ids {
                if let Some(&v) = aliases.get(id) {
                    *id = v;
                }
            }
        }
    }
}
