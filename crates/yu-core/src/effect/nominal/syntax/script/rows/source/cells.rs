//! §3c.6, §4.6. Keep a nominal wrapper on the two occurrences of the
//! contents and the latent row of run. Applying a reference as if it
//! were an arrow is not a valid elimination.
use super::*;
mod linked;

fn reference_head() -> Head {
    Head {
        owner: Nominal::Reference,
        name: "ref".into(),
        layout: None,
    }
}

impl Graph {
    fn reference_shape(&mut self, center: Id, latent: Id, provided: bool) -> Id {
        let argument = self.arrow(center, center, latent);
        self.variant(reference_head(), argument, provided)
    }

    pub(super) fn reference_constructor(&mut self, record: Id) -> Id {
        // Apply the universally quantified run field to the identity.
        // The callback row is fresh per use and contributes nothing here.
        let center = self.port();
        let empty = self.row();
        let identity = self.arrow(center, center, empty);
        let run = self.port();
        self.require_field(record, "run".to_owned(), run);
        let latent = self.row();
        let returned = self.call(run, identity, None, latent);
        self.require(returned, Bound::UNIT);
        self.reference_shape(center, latent, true)
    }

    pub(super) fn reference_get(&mut self, reference: Id) -> Id {
        let latent = self.row();
        let center = self.access(reference, latent);
        let unit = self.literal(Bound::UNIT);
        self.require(unit, Bound::UNIT);
        self.arrow(unit, center, latent)
    }

    // §4.6. Open the quantified callback row separately at each
    // projection. The read and write positions share the same center.
    pub(super) fn reference_update(&mut self, reference: Id) -> Id {
        let now = self.row();
        let center = self.access(reference, now);
        let callback = self.port();
        let updated = self.call(callback, center, None, now);
        self.flow(updated, center);
        let unit = self.literal(Bound::UNIT);
        self.arrow(callback, unit, now)
    }

    // A declared ref fixes the same center on both sides of run's
    // callback, even if this particular binding is never read.
    pub(super) fn annotate_reference(&mut self, id: Id) -> (Id, Id) {
        let center = self.port();
        let latent = self.row();
        let argument = self.arrow(center, center, latent);
        self.annotate_variant(id, reference_head(), argument);
        (center, latent)
    }

    pub(super) fn reference_parameter(&mut self) -> Id {
        let center = self.port();
        // ReferenceHeads.at_iff, same_center. If this parameter later
        // acquires a sequence center, the caller chooses the head for
        // both reading and writing. Neither length nor a spread pins it.
        self.open_sequence_head(center);
        let latent = self.row();
        self.reference_shape(center, latent, false)
    }

    fn access(&mut self, reference: Id, now: Id) -> Id {
        let center = self.port();
        let latent = self.row();
        let expected = self.reference_shape(center, latent, false);
        self.flow(reference, expected);
        self.include(latent, now);
        center
    }
}

impl Source<'_, '_> {
    pub(super) fn reference_binding(
        &mut self,
        env: &mut HashMap<String, Id>,
        head: &Node,
        value: Id,
        now: &mut Id,
    ) -> Option<()> {
        if let Some(key) = references::key(head) {
            if head.next_sibling().is_some() {
                return None;
            }
            let expected = self.g.reference_parameter();
            self.g.flow(value, expected);
            env.insert(key, value);
            return Some(());
        }
        let t = tokens(head).next()?;
        let name = t.text().strip_prefix('$')?;
        let center = if let Some(ann) = head.next_sibling() {
            if ann.kind() != K::PatternTypeAnnotation {
                return None;
            }
            // The annotated cell chooses the layout, including a literal
            // [] and its enclosing operator chain. Publishing those sites a
            // second time would pin the layout to the importing image.
            self.g.discard_empty_sites(value);
            self.ascribe(value, &one(&ann, K::TypeExpression).ok()?)?
        } else {
            let center = self.g.port();
            self.g.flow(value, center);
            // A declared annotation already chooses its own layout.
            self.g.column_cell(head, center, value, env);
            center
        };
        self.g.list_constructions.push((head.clone(), center));
        members::local(self.d, self.g, head, center);
        self.g.settle(center);
        let (parent, reference) = self.local_reference(head, name, center);
        let written = if head.next_sibling().is_some() {
            center
        } else {
            value
        };
        if let Some(ty) = self.g.closed_record_annotations.get(&written) {
            self.g
                .closed_record_references
                .insert(reference, ty.clone());
        }
        env.insert(t.text().to_owned(), reference);
        // The initializer has already run. The handler only encloses
        // the suffix, leaving any returned function's latent row alone.
        let body = self.g.row();
        self.g.residual(body, vec![(parent, 0)], *now);
        *now = body;
        Some(())
    }

    fn local_reference(&mut self, head: &Node, name: &str, center: Id) -> (u64, Id) {
        // Catalog parents count up from zero. Local handlers use the
        // opposite end of the space, keyed by the binder, not its name.
        let parent = {
            let mut keys = self.d.decisions.reference_keys.borrow_mut();
            let fresh = u64::MAX - keys.len() as u64;
            *keys.entry(head.clone()).or_insert(fresh)
        };
        let effect = self.g.row();
        let operation = Operation {
            parent,
            op: 0,
            name: crate::effect::nominal::syntax::surface::reference::label(head, name).into(),
        };
        self.g.emit(operation, effect);
        let reference = self.g.reference_shape(center, effect, true);
        (parent, reference)
    }

    // A private layout or effect query can inspect a previously
    // allocated location. A column store is known to be a list, even
    // when its element type has no scalar tag. All aliases share one
    // port. Never open a custom or selected run.
    pub(super) fn captured_cell(&mut self, value: &Data, key: &str, site: &Node) -> Option<Id> {
        let Data::Cell(cell) = value else { return None };
        let references::Storage {
            id,
            origin,
            slots,
            ty,
            projection,
        } = cell.single_storage(site)?;
        // A later root gets a fresh graph. Restore the whole invariant
        // center, including the fixed siblings of any fields.
        if let Some(top) = projection {
            let center = top.bind(self.g);
            if let Some(&(slot, _)) = self.d.stored.cell_items.get(origin)
                && let Some(item) = self.g.list_center(center)
            {
                let shared = self.g.shared_value(slot);
                self.g.flow(item, shared);
                self.g.flow(shared, item);
            }
            if matches!(top, ItemCenter::List(Container::Literal, _))
                && let Data::Segments(parts) = slots
            {
                self.g.sequence_cell(center, parts.last()?.end, site);
            }
            let (_, reference) = self.local_reference(origin, key.strip_prefix('$')?, center);
            return Some(reference);
        }
        if let Some(&(slot, kind)) = self.d.stored.cell_items.get(origin) {
            let item = self.g.shared_value(slot);
            // Across statement roots a write to a weak list supplies
            // another element. It does not declare the arity of a tuple
            // (or of a nested component) for every other producer.
            self.g.reopen_item(item, ItemOrigin::Construction, false);
            // The closed structure owner is part of a column layout.
            // Retain it before resolving a field on an otherwise open
            // element. Scalar lane tags are only construction bounds.
            if let Data::Columns(cols) = slots
                && let lists::RowShape::Record(Some(name), _) = &cols.shape
                && let Some(layout) = self.d.attached.layouts.get(name)
                && layout.arity == 0
            {
                let value = products::nominal(self.d, self.g, layout.id, true)?;
                self.g.flow(value, item);
            }
            let center = self.g.sequence(item, true, kind);
            let (_, reference) = self.local_reference(origin, key.strip_prefix('$')?, center);
            return Some(reference);
        }
        // An array and a list use identical runtime slots, including
        // inside the rows of a column store. Restore their declared
        // heads even when no fields need dynamic storage.
        if matches!(
            slots,
            Data::Record(None, _)
                | Data::Symbol(Tag::Enum(_), _)
                | Data::Variant(..)
                | Data::Tuple(_)
                | Data::List(_)
                | Data::Columns(_)
                | Data::Sequence(_)
                | Data::Segments(_)
        ) && let Some(ty) = ty
        {
            let center = self.g.port();
            annotate_value(self.d, self.g, center, ty, false)?;
            // Stored item packets have no column layout to witness the
            // initializer's type. Supply the declared sequence in this
            // graph before solving reads and writes through aliases.
            if matches!(slots, Data::Segments(_)) {
                self.g.supply_stored_sequence(center);
            }
            let (_, reference) = self.local_reference(origin, key.strip_prefix('$')?, center);
            if let Some(record) = self.g.closed_record_annotations.get(&center) {
                self.g
                    .closed_record_references
                    .insert(reference, record.clone());
            }
            return Some(reference);
        }
        if let Data::Segments(xs) = slots {
            let item = xs.first()?.top.as_ref()?.bind_item(self.g)?;
            let center = self.g.list(item, true);
            let (_, reference) = self.local_reference(origin, key.strip_prefix('$')?, center);
            return Some(reference);
        }
        // A separate scalar capture (for example, a string splice) must
        // not prevent solving the rest of a later root. Preserve a written
        // type such as any instead of exposing the initializer's tag.
        if self.g.linked_cells.is_none()
            && let Data::Scalar(base, _) = slots
        {
            let center = if let Some(ty) = ty {
                let center = self.g.port();
                annotate_value(self.d, self.g, center, ty, false)?;
                center
            } else {
                self.g.literal(Bound::scalar(*base))
            };
            let (_, reference) = self.local_reference(origin, key.strip_prefix('$')?, center);
            return Some(reference);
        }
        let cells = self.g.linked_cells.as_ref()?;
        if let Some(&reference) = cells.get(&id) {
            return Some(reference);
        }
        let center = match slots {
            Data::List(_) | Data::Sequence(_) | Data::Columns(_) => {
                let item = self.g.port();
                self.g.list(item, true)
            }
            _ => self
                .g
                .constant(slots)
                .or_else(|| Some(self.g.literal(Bound::scalar(slots.upper_tag()?))))?,
        };
        let (_, reference) = self.local_reference(origin, key.strip_prefix('$')?, center);
        self.g.linked_cells.as_mut()?.insert(id, reference);
        Some(reference)
    }

    pub(super) fn reference_use(&mut self, head: &Node, now: Id) -> Option<Id> {
        let alias = references::key(head);
        let token = tokens(head).next()?;
        let key = alias.as_deref().unwrap_or(token.text());
        if !key.starts_with('$') {
            return None;
        }
        let reference = self.reference_binding_at(key, head)?;
        if alias.is_some() {
            Some(reference)
        } else {
            Some(self.g.access(reference, now))
        }
    }

    fn reference_binding_at(&mut self, key: &str, site: &Node) -> Option<Id> {
        if let Some(&reference) = self.params.get(key) {
            return Some(reference);
        }
        // A registered global capture can still require the executable
        // path. Diagnose only genuinely missing reference bindings.
        match self.d.global_at(self.position, key, site) {
            Ok(Some(value)) => return self.captured_cell(value, key, site),
            Ok(None) => {
                let missing = self.d.locate(site, error(site, Cause::Unknown(key.into())));
                self.schedule.missing.get_or_insert(missing);
            }
            Err(e) if matches!(e.cause, Cause::BeforeInitialization(_)) => (),
            Err(e) => self.schedule.invalid = Some(self.d.locate(site, e)),
        }
        None
    }

    fn declared_write_scalar(&self, reference: Id, path: &[Node]) -> Option<(Node, Base)> {
        let ty = self.g.closed_record_references.get(&reference)?;
        if ty.kind() == K::NamedRecordType {
            return products::required_scalar_field(self.d, ty, path);
        }
        // For generics retain the existing immediate named-struct case.
        let [field] = path else {
            return None;
        };
        let closed = self.d.closed_structure_annotation(ty)?;
        if closed.layout.positional
            || !self
                .d
                .shapes
                .get(&closed.name)
                .is_some_and(|shape| shape.named_struct)
            || !self.d.bundled.visible(&closed.name, field)
        {
            return None;
        }
        let name = identifier(field).ok()?;
        let (_, attached::Column::Parameter(i)) = closed
            .layout
            .fields
            .as_ref()?
            .iter()
            .find(|(key, _)| *key == name)?
        else {
            return None;
        };
        let attached::StructureArgument::Fixed(annotation, attached::Upper::Scalar(base)) =
            &closed.args[*i]
        else {
            return None;
        };
        Some((annotation.clone(), *base))
    }

    pub(super) fn reference_assignment(&mut self, nodes: &[Node], now: Id) -> Option<Id> {
        let [head, indices @ .., tail] = nodes else {
            return None;
        };
        let key = references::key(head)?;
        let reference = self.reference_binding_at(&key, head)?;
        let op = control::compound(tail);
        let (steps, index) = control::assignment_path(indices)?;
        let mut keys = Vec::new();
        for step in steps.iter().filter(|s| s.kind() == K::IndexTail) {
            let key = single(&one(step, K::IndexItem).ok()?).ok()?;
            keys.push(self.ordered(now, |s, r| s.expr(&key, r))?);
        }
        let mut keys = keys.into_iter();
        let index = if let Some(index) = index {
            let item = single(&one(index, K::IndexItem).ok()?).ok()?;
            Some(self.ordered(now, |s, r| s.expr(&item, r))?)
        } else {
            None
        };
        let rhs = self.ordered(now, |s, r| s.expr(&single(tail).ok()?, r))?;
        let mut current = self.g.access(reference, now);
        if !steps.is_empty() {
            let mut known = self.g.reference_center(reference);
            for field in steps {
                if field.kind() == K::IndexTail {
                    // The same index reads and replaces one element.
                    // List flow equates both views of its invariant type.
                    self.g.require(keys.next()?, Bound::scalar(Base::Int));
                    let item = self.g.port();
                    let list = self.g.indexed_sequence(item);
                    self.g.flow(current, list);
                    current = item;
                    known = known.and_then(|id| self.g.list_center(id));
                    continue;
                }
                let name = identifier(field).ok()?;
                let key = Field::Name(name.clone());
                known = known.and_then(|id| self.g.products.get(&id)?.get(&key).copied());
                // A known structural field can supply its element type before
                // probing the replacement. Nominal fields still need lookup.
                current = if known.is_some() {
                    let result = self.g.port();
                    self.g.require_field(current, name, result);
                    result
                } else {
                    self.project(field, key, now, current, now)
                };
                self.g.field_writes.insert(current);
            }
        }
        let item = (index.is_some() && op.is_some()).then(|| self.g.port());
        let rhs = if let Some((op, site)) = op {
            self.infix_result(op, tail, site, item.unwrap_or(current), rhs, now)?
        } else {
            rhs
        };
        if let Some(index) = index {
            self.g.write_element(current, index, rhs, item);
        } else if !steps.is_empty() {
            // Keep the declaration of this local storage, not the tag of
            // its old value or a new bound inferred from this same write.
            let checked =
                if let Some((annotation, base)) = self.declared_write_scalar(reference, steps) {
                    let bound = Bound::scalar(base);
                    self.g.annotate(current, bound);
                    self.g.demand_site(
                        self.d,
                        current,
                        bound,
                        &annotation,
                        OriginKind::TypeAnnotation,
                    );
                    if matches!(base, Base::Rat | Base::Float) {
                        self.g.inner_representations.push((tail.clone(), base));
                    }
                    // An existing field has the same subtype check as a fixed
                    // field, not an implicit user-defined cast boundary.
                    rhs
                } else {
                    // As for a whole-cell write, resolve the field against
                    // its location before imposing the replacement shape.
                    if op.is_none() {
                        self.g.note_branch_join(current);
                    }
                    self.g.expected(rhs, current)
                };
            if op.is_none()
                && (self.g.products.contains_key(&checked) || self.g.list_center(checked).is_some())
            {
                // A replacement supplies a lower bound. Only a resolved
                // storage demand can choose a structural layout for it.
                self.g.alternative(checked, current);
            } else {
                self.g.flow(checked, current);
            }
        } else {
            // A replacement contributes a lower bound. Let the reference
            // expose a declared any before fixing the shape of the value.
            if op.is_none() {
                self.g.note_branch_join(current);
            }
            let checked = self.g.expected(rhs, current);
            self.g.flow(checked, current);
        }
        Some(self.g.literal(Bound::UNIT))
    }
}
