//! §6.2–3, ScriptAttachedRole. The tuple inside a nominal receiver
//! carries the declaration's parameters in order, never the field order.
use super::*;
use crate::effect::nominal::syntax::script::attached::{Column, Layout as Receiver};

pub(super) enum Discharge {
    Stable,
    Changed,
    Conflict,
}

impl Graph {
    pub(in super::super) fn with_outputs(
        catalog: &attached::Catalog,
        effects: &effects::Catalog,
    ) -> Self {
        Self {
            siblings: (!effects.siblings.is_empty()).then(|| effects.siblings.clone()),
            outputs: catalog.outputs.clone(),
            scalar_methods: catalog.scalar_methods.clone(),
            enum_parameters: catalog.kinds.descriptions.clone(),
            option_owner: catalog.option_owner,
            ..Self::default()
        }
    }

    pub(in super::super) fn list_field_key(
        &mut self,
        name: &Arc<str>,
        layout: &Arc<Receiver>,
        inner: Id,
    ) -> Id {
        let head = Head {
            owner: Nominal::Projected(layout.id),
            name: name.clone(),
            layout: Some(layout.clone()),
        };
        let list = self.list(inner, true);
        let tuple = self.port();
        self.product(tuple, Product::from([(Field::Index(0), list)]), true);
        self.variant(head, tuple, true)
    }

    pub(in super::super) fn nominal_output(&mut self, id: usize, provided: bool) -> Option<Id> {
        let (name, layout) = self.outputs.as_ref()?.get(&id)?;
        let head = Head {
            owner: Nominal::projected(name, id),
            name: name.clone(),
            layout: Some(layout.clone()),
        };
        let tuple = self.port();
        self.product(tuple, Product::new(), provided);
        Some(self.variant(head, tuple, provided))
    }

    // Associated effects are produced here. They are visible to a local
    // catch and provide no evidence for selecting the dictionary itself.
    pub(in super::super) fn dictionary_row(&mut self, id: Id) {
        self.opened.insert(
            id,
            Grant {
                permission: Permission::Glob,
                ..Grant::default()
            },
        );
    }

    pub(in super::super) fn constructor_value(&self, source: Id) -> bool {
        self.variants.get(&source).is_some_and(|(head, _)| {
            matches!(
                head.owner,
                Nominal::Enum(_) | Nominal::MultiEnum(_) | Nominal::Error { .. }
            ) || head.layout.as_ref().is_some_and(|l| l.debug.is_some())
        })
    }

    pub(in super::super) fn closed_structure(&self, source: Id) -> Option<&str> {
        self.closed_nominals
            .contains(&source)
            .then(|| self.declared_owner(source))
            .flatten()
    }

    pub(in super::super) fn is_reference(&self, id: Id) -> bool {
        self.variants
            .get(&id)
            .is_some_and(|(head, _)| head.owner == Nominal::Reference)
    }

    pub(in super::super) fn reference_center(&self, id: Id) -> Option<Id> {
        let (head, argument) = self.variants.get(&id)?;
        if head.owner != Nominal::Reference {
            return None;
        }
        self.arrow_input(*argument)
    }

    pub(in super::super) fn error_owner(&self, source: Id) -> Option<&str> {
        let (head, _) = self.variants.get(&source)?;
        matches!(head.owner, Nominal::Error { unary: false, .. }).then_some(&head.name)
    }

    pub(in super::super) fn declared_head(&self, source: Id) -> Option<&Head> {
        self.variants.get(&source).map(|(head, _)| head)
    }

    pub(in super::super) fn declared_owner(&self, source: Id) -> Option<&str> {
        let head = self.declared_head(source)?;
        if let Nominal::Opaque(name) = head.owner {
            return Some(name);
        }
        head.layout.as_ref()?;
        Some(&head.name)
    }

    // Only copy the declaration from the probe. A probe's fresh
    // parameter ports do not exist in the live component.
    pub(in super::super) fn declared_field(
        &self,
        source: Id,
        field: &str,
    ) -> Option<(Head, Column)> {
        let (head, _) = self.variants.get(&source)?;
        // The positional names used by a generated body are private
        // to its anonymous product, not fields of the nominal value.
        let layout = head.layout.as_ref()?;
        if layout.positional {
            return None;
        }
        let fields = layout.fields.as_ref()?;
        let (_, column) = fields.iter().find(|(name, _)| name == field)?;
        Some((head.clone(), *column))
    }

    pub(in super::super) fn project_field(
        &mut self,
        source: Id,
        head: Head,
        column: Column,
        result: Id,
    ) -> Option<()> {
        let arity = head.layout.as_ref()?.arity;
        let tuple = self.port();
        let mut params = Product::new();
        for i in 0..arity {
            let port = if matches!(column, Column::Parameter(n) if i == n) {
                result
            } else {
                self.port()
            };
            params.insert(Field::Index(i), port);
        }
        if let Column::Fixed(base) = column {
            self.supply(result, Bound::scalar(base));
            if self.field_writes.contains(&result) {
                self.require(result, Bound::scalar(base));
            }
        }
        self.product(tuple, params, false);
        let demand = self.variant(head, tuple, false);
        self.flow(source, demand);
        Some(())
    }

    pub(in super::super) fn nominal_slot(
        &mut self,
        layout: &Receiver,
        i: usize,
        value: Id,
        provided: bool,
    ) -> Id {
        if layout.stores_input(i) {
            // x occurs at both polarities. Satisfying a projection must
            // pass its key demand back to the original stored function,
            // including through a polymorphic wrapper.
            let row = self.row();
            let port = self.arrow(value, value, row);
            if !provided {
                self.callable(port);
            }
            port
        } else if layout.invariant_parameter(i) {
            self.list(value, provided)
        } else {
            value
        }
    }

    pub(in super::super) fn wrapped_key(
        &mut self,
        catalog: &attached::Catalog,
        cmd: &attached::Command,
        inner: Id,
        output: Option<Id>,
        provided: bool,
    ) -> Option<Id> {
        let name = cmd.name.as_str();
        let layout = catalog.layouts.get(name)?;
        let mut args = Product::new();
        for i in 0..cmd.arity {
            let value = if i == cmd.key { inner } else { output? };
            args.insert(
                Field::Index(i),
                self.nominal_slot(layout, i, value, provided),
            );
        }
        let tuple = self.port();
        self.product(tuple, args, provided);
        let head = Head {
            owner: Nominal::projected(name, layout.id),
            name: name.into(),
            layout: Some(layout.clone()),
        };
        Some(self.variant(head, tuple, provided))
    }

    pub(in super::super) fn projected_receiver(
        &mut self,
        name: &str,
        layout: &Arc<Receiver>,
        record: Id,
    ) -> Option<Id> {
        let fields = layout.fields.as_ref()?;
        // A single occurrence in a complete record supplies the whole
        // argument. Keep the field obligation for width and conflicts.
        // Multiple occurrences still flow into a fresh join.
        let reuse = !layout.repeated && self.closed_product(record);
        let mut params = vec![None; layout.arity];
        let mut required = Product::new();
        for (name, ty) in fields {
            let value = match ty {
                Column::Parameter(i) => *params[*i].get_or_insert_with(|| {
                    if reuse
                        && let Some(&arg) = self.products[&record].get(&Field::Name(name.clone()))
                        && self.closed_nominals.contains(&arg)
                    {
                        return arg;
                    }
                    self.port()
                }),
                Column::Fixed(base) => {
                    let value = self.port();
                    self.require(value, Bound::scalar(*base));
                    value
                }
            };
            required.insert(Field::Name(name.clone()), value);
        }
        let input = self.port();
        self.product(input, required, false);
        let record = self.expected(record, input);
        self.flow(record, input);
        let tuple = self.port();
        let items = params
            .into_iter()
            .enumerate()
            .map(|(i, v)| (Field::Index(i), v.unwrap_or_else(|| self.port())))
            .collect();
        self.product(tuple, items, true);
        let head = Head {
            owner: Nominal::projected(name, layout.id),
            name: name.into(),
            layout: Some(layout.clone()),
        };
        Some(self.variant(head, tuple, true))
    }

    // Also used to rule out any shape-changing selection while
    // checking a default and its continuation in one pass.
    pub(super) fn can_select(&self, source: Id, selector: &Selector) -> bool {
        selector.explicit
            || (self.scalar_methods.enabled() && self.leaf(source))
            || selector.unary().is_some()
            || self.has_assumptions()
            || self
                .variants
                .get(&source)
                .is_some_and(|(h, _)| h.layout.is_some())
    }

    // Each successful wave removes at least one demand. Open inputs,
    // including earlier associated variables, cannot select an impl.
    pub(super) fn discharge_projections(
        &mut self,
        divisions: &mut divisions::Plan,
    ) -> Option<Discharge> {
        self.selection_error = None;
        if self.elements.is_empty()
            || (!self.has_assumptions()
                && !self.scalar_methods.enabled()
                && !self.variants.values().any(|(h, _)| h.layout.is_some())
                && !self.elements.iter().any(|(_, k, _)| {
                    k.as_ref()
                        .is_some_and(|s| s.explicit || s.unary().is_some())
                }))
        {
            return Some(Discharge::Stable);
        }
        let inputs = self.element_inputs();
        divisions.advance(self, &inputs);
        let mut weak = weak_keys::Plan::new(self, &inputs);
        let reads = prerequisites::Reads::new(inputs);
        // During selection only row offers and diagnostics are recorded.
        // Receiver edges and bounds change after this wave, never within it.
        let mut done = attached::evidence::Completed::new();
        let mut picked = Vec::new();
        for (source, key, item) in std::mem::take(&mut self.elements) {
            if let Some(selector) = &key
                && self.can_select(source, selector)
            {
                use attached::evidence::{self, InputKey};
                let mut receiver = None;
                let mut exact = None;
                let selected = if let Some(role) = selector.unary() {
                    use attached::ReceiverKey;
                    // Rigid parameters use the same given dictionaries as
                    // keyed methods. Only a concrete scalar has no layout.
                    (|| {
                        if let Some((id, _)) = self.nominal(source) {
                            let input =
                                ReceiverKey::Nominal(id, self.variants[&source].0.name.clone());
                            role.unary_instance(&input)
                                .inspect_err(|_| receiver = Some(input))?;
                        } else if let Some(center) = self.list_center(source) {
                            let element = self.list_element_key(center, &reads)?;
                            if let attached::Upper::Scalar(b) = element {
                                exact = Some(b);
                            }
                            let input = ReceiverKey::List(element);
                            let answer = role
                                .closed_answer(&input)
                                .inspect_err(|_| receiver = Some(input))?;
                            return Ok((answer.value, answer.rows));
                        } else if let Some(fields) = self.products.get(&source)
                            && !product::tuple(fields)
                        {
                            if !self.known_record_sources(source) {
                                return Err(attached::Selection::Open);
                            }
                            let names = fields
                                .keys()
                                .filter(|key| !self.is_optional(source, key))
                                .filter_map(|k| match k {
                                    Field::Name(key) => Some(key.clone()),
                                    _ => None,
                                })
                                .collect();
                            let input = ReceiverKey::Record(names);
                            let answer = role
                                .field_answer(&input, |name| {
                                    fields.get(&Field::Name(name.to_owned())).copied()
                                })
                                .inspect_err(|_| receiver = Some(input))?;
                            return Ok((answer.value, answer.rows));
                        } else if self.leaf(source) {
                            let input = match weak.read(role.id, item) {
                                Some(key) => InputKey::Fixed(key?),
                                None => self.input_key(source, &reads)?,
                            };
                            if let InputKey::Fixed(b) = input {
                                let input = ReceiverKey::Scalar(b);
                                let answer = role
                                    .closed_answer(&input)
                                    .inspect_err(|_| receiver = Some(input))?;
                                exact = Some(b);
                                weak.selected(role.id, item);
                                return Ok((answer.value, answer.rows));
                            }
                        } else {
                            return Err(attached::Selection::Missing);
                        }
                        let answer = evidence::resolve_in(
                            &prerequisites::Wave {
                                graph: self,
                                reads: &reads,
                            },
                            source,
                            role.id,
                            InputKey::Unary,
                            |port| self.input_key(port, &reads),
                            &mut done,
                        )?;
                        if self.probing {
                            self.assumed
                                .selected
                                .push((source, role.id, InputKey::Unary));
                        }
                        Ok((answer.value, answer.rows))
                    })()
                } else {
                    let role = selector.role_id();
                    let input = if selector.collection {
                        let (head, _) = self.variants.get(&selector.port)?;
                        let id = head.layout.as_ref()?.id;
                        self.variants
                            .get(&source)
                            .and_then(|(h, _)| h.layout.as_ref())
                            .and_then(|l| l.projected(role))
                            .map(|ty| InputKey::ListField(id, ty))
                            .ok_or(attached::Selection::Missing)
                    } else if let Some(key) = weak.read(role, item) {
                        key.map(InputKey::Fixed)
                    } else {
                        self.input_key(selector.port, &reads)
                    };
                    input.and_then(|key| {
                        if let InputKey::Fixed(base) = key {
                            exact = Some(base);
                        }
                        let answer = evidence::resolve_in(
                            &prerequisites::Wave {
                                graph: self,
                                reads: &reads,
                            },
                            source,
                            role,
                            key,
                            |p| self.input_key(p, &reads),
                            &mut done,
                        )?;
                        if self.probing && !matches!(key, InputKey::Rigid(_)) {
                            self.assumed.selected.push((source, role, key));
                        }
                        if exact.is_some() {
                            weak.selected(role, item);
                        }
                        #[cfg(test)]
                        if let Some(base) = exact {
                            self.record_prerequisite(source, role, base, &answer);
                        }
                        Ok((answer.value, answer.rows))
                    })
                };
                // A missing or ambiguous implementation can still have
                // fully known inputs. Retain the key so emission reports
                // the same lookup error as for a literal argument.
                if matches!(
                    selected,
                    Ok(_) | Err(attached::Selection::Missing | attached::Selection::Ambiguous)
                ) {
                    if let Some(inputs) = &mut self.cell_role_inputs
                        && selector.declaration.is_some()
                    {
                        // A closed list instance is keyed on the element.
                        if selector.unary().is_some() {
                            let item = self.wide_items.read(source, self.ports[source].item);
                            inputs.insert(item.unwrap_or(source));
                        } else {
                            inputs.insert(source);
                            inputs.insert(selector.port);
                        }
                    }
                    if let Some(b) = exact {
                        self.retain_input(source, selector, item, b);
                    }
                }
                match selected {
                    Ok((value, rows)) => {
                        for &(slot, row) in &selector.rows {
                            self.offer(row, &rows[slot]);
                        }
                        picked.push((value, item, key?.consumed));
                        continue;
                    }
                    Err(attached::Selection::Open) => (),
                    Err(issue) => {
                        let name = selector
                            .declaration
                            .as_ref()
                            .map_or("Index", |r| r.name.as_str());
                        let visible = self.visible_member(item, selector);
                        self.selection_error.get_or_insert_with(|| {
                            if let (Some(input), Some(role)) = (receiver, &selector.declaration) {
                                SelectionError::Unary(role.clone(), input, visible, issue)
                            } else {
                                SelectionError::Role(name.into(), issue)
                            }
                        });
                    }
                }
            }
            self.elements.push((source, key, item));
        }
        drop(done);
        weak.commit(self);
        let changed = !picked.is_empty();
        let mut structural = false;
        for (column, item, consumed) in picked {
            divisions.wake(item);
            use attached::evidence::ValueOf;
            let Some(column) = column else {
                continue;
            };
            for (arg, invariant) in consumed {
                let arg = if invariant {
                    self.list_center(arg)?
                } else {
                    arg
                };
                match column {
                    ValueOf::Input(actual) => {
                        structural |= !self.leaf(actual) || !self.leaf(arg);
                        self.flow(arg, actual);
                        if invariant {
                            self.flow(actual, arg);
                        }
                    }
                    ValueOf::Sequence(kind, base) => {
                        let expected = self.sequence_output(kind, base, false);
                        self.flow(arg, expected);
                        if invariant {
                            let actual = self.sequence_output(kind, base, true);
                            self.flow(actual, arg);
                        }
                        structural = true;
                    }
                    ValueOf::Nominal(id) => {
                        let expected = self.nominal_output(id, false)?;
                        self.flow(arg, expected);
                        if invariant {
                            let actual = self.nominal_output(id, true)?;
                            self.flow(actual, arg);
                        }
                        structural = true;
                    }
                    ValueOf::Fixed(base) => {
                        if !self.leaf(arg) {
                            return Some(Discharge::Conflict);
                        }
                        self.require(arg, Bound::scalar(base));
                        if invariant {
                            self.supply(arg, Bound::scalar(base));
                        }
                    }
                }
            }
            match column {
                ValueOf::Input(actual) => {
                    structural |= !self.leaf(actual) || !self.leaf(item);
                    self.flow(actual, item);
                }
                ValueOf::Sequence(kind, base) => {
                    let actual = self.sequence_output(kind, base, true);
                    self.flow(actual, item);
                    structural = true;
                }
                ValueOf::Nominal(id) => {
                    let actual = self.nominal_output(id, true)?;
                    if let Some((head, _)) = self.variants.get(&item)
                        && head.owner != self.variants.get(&actual)?.0.owner
                    {
                        return Some(Discharge::Conflict);
                    }
                    self.flow(actual, item);
                    structural = true;
                }
                ValueOf::Fixed(base) => {
                    if !self.leaf(item) {
                        return Some(Discharge::Conflict);
                    }
                    self.supply(item, Bound::scalar(base));
                }
            }
        }
        // Previously unshaped aliases of this output may themselves
        // become nominal receivers or functions. Reopen those edges.
        if structural {
            self.pending.extend(self.before.edges());
            self.before.reset();
        }
        Some(if changed {
            Discharge::Changed
        } else {
            Discharge::Stable
        })
    }
}

impl Graph {
    // Receivers.construct_valid. An upper bound or the first lower bound
    // of a join is insufficient. A provided nullary constructor has no
    // input slots that a later constraint could specialize.
    pub(in super::super) fn closed_instance<'a>(
        &self,
        source: Id,
        role: &'a attached::Signature,
    ) -> Option<&'a attached::UnaryInstance> {
        if !self.closed_nominals.contains(&source) || self.probing || self.has_assumptions() {
            return None;
        }
        let (head, _) = self.variants.get(&source)?;
        let layout = head.layout.as_ref()?;
        if layout.arity != 0
            || !layout
                .dictionary(role.id, attached::InputKey::Unary)
                .ok()?
                .needs
                .is_empty()
        {
            return None;
        }
        role.unary_instance(&attached::ReceiverKey::Nominal(
            layout.id,
            head.name.clone(),
        ))
        .ok()
    }
}

// Only a sink with one producer can bypass the receiver probe. Extra
// incoming edges can be cut at a join, and outgoing edges can impose an
// unrelated shape. Keep any pass that can rewrite the input on the
// ordinary path. MAX means unconnected. Excluded ports point to themselves.
pub(in super::super) struct FieldInputs {
    sources: Vec<Id>,
    edges: usize,
    defaults: usize,
}

impl FieldInputs {
    // Each selected field appends equations. Only the original ports
    // can be receivers of the pending reads. Index each new edge once.
    pub(in super::super) fn extend(&mut self, g: &Graph) -> Option<()> {
        if !g.stable_field_inputs()
            || self.edges > g.pending.len()
            || self.defaults != g.defaults.len()
        {
            return None;
        }
        self.index(g);
        Some(())
    }

    fn index(&mut self, g: &Graph) {
        for &(s, t) in g.pending.range(self.edges..) {
            if let Some(input) = self.sources.get_mut(s) {
                *input = s;
            }
            if let Some(input) = self.sources.get_mut(t) {
                *input = if *input == Id::MAX || *input == s {
                    s
                } else {
                    t
                };
            }
        }
        self.edges = g.pending.len();
    }

    pub(in super::super) fn vacant(&self, t: Id) -> bool {
        self.sources[t] == Id::MAX
    }
}

impl Graph {
    pub(super) fn stable_field_inputs(&self) -> bool {
        self.pending_calls.is_empty()
            && self.indexed_writes.is_empty()
            && self.casts.is_none()
            && self.families.is_none()
            && !self.has_top
            && self.shared.values.is_empty()
            && self.spreads.is_empty()
            && self.product_bounds.is_empty()
    }

    pub(in super::super) fn field_inputs(&self) -> Option<FieldInputs> {
        if self.variants.is_empty() || !self.stable_field_inputs() || self.has_dense_operations() {
            return None;
        }
        let mut slots = vec![Id::MAX; self.ports.len()];
        for d in &self.defaults {
            slots[d.to] = d.to;
            if d.thunk
                && let Some(a) = self.arrow_at(d.to)
            {
                slots[a.output] = a.output;
            }
        }
        let mut inputs = FieldInputs {
            sources: slots,
            edges: 0,
            defaults: self.defaults.len(),
        };
        inputs.index(self);
        Some(inputs)
    }

    pub(in super::super) fn field_producer(&self, inputs: &FieldInputs, t: Id) -> Option<Id> {
        if self.declared_owner(t).is_some() {
            return Some(t);
        }
        let s = inputs.sources[t];
        (s != Id::MAX
            && s != t
            && self.free_leaf(t)
            && self.before[t].is_empty()
            && self.enum_sites.get(&s) == Some(&true)
            && self.declared_owner(s).is_some()
            && !self.is_reference(s))
        .then_some(s)
    }
}
