//! RoleAtUse. A closed constructor supplies evidence while reading the
//! receiver. Open inputs still need an ordinary dictionary demand.
use super::*;
use attached::{Column, Contract, Output, Signature};

impl<'a> Source<'a, '_> {
    // Called only for reads, before descending into the ordinary arguments.
    // A miss must leave no fresh ports or plans on the graph.
    pub(in super::super) fn read_field(
        &mut self,
        field: &Node,
        key: Field,
        action: Id,
        value: Id,
        now: Id,
    ) -> Option<Id> {
        let Some((contract, instance)) = self.receiver_method(field, &key, value) else {
            return Some(self.project(field, key, action, value, now));
        };
        let output = match (contract.value, instance.output) {
            _ if contract.receiver_result => value,
            (Some(b), _) | (None, Some(Output::Direct(Column::Fixed(b)))) => {
                self.g.literal(Bound::scalar(b))
            }
            (None, Some(Output::Nominal(id))) => self.g.nominal_output(id, true)?,
            (None, Some(Output::Sequence(kind, base))) => self.g.sequence_output(kind, base, true),
            _ => return Some(self.project(field, key, action, value, now)),
        };
        self.g.representation_site(value, field);
        self.g.keyed_sites.push(field.clone());
        self.g.include(action, now);
        let (result, latent) = if contract.receiver_input {
            // The receiver is a closed nullary nominal. Check the second
            // occurrence against its identity, without joining two heads.
            let attached::ReceiverKey::Nominal(id, _) = instance.input else {
                return None;
            };
            let demand = self.g.nominal_output(id, false)?;
            let result = self.g.port();
            let method = self.g.parameter_arrow(result, None, Some(output));
            self.g.flow(method.input, demand);
            self.g.await_method(result);
            self.g.select_formal(result, demand, None);
            (result, method.latent)
        } else if let Some(arg) = &contract.ordinary {
            let result = self.g.port();
            let method = self.g.parameter_arrow(result, None, Some(output));
            let demand = method_input(self.g, method, arg)?;
            self.g.await_method(result);
            self.g.select_formal(result, demand, None);
            (result, method.latent)
        } else {
            (output, now)
        };
        for (slot, row) in method_rows(self.g, contract, latent) {
            self.g.offer(row, &instance.rows[slot]);
        }
        #[cfg(test)]
        tests::CLOSED.update(|n| n + 1);
        Some(result)
    }

    fn receiver_method(
        &self,
        field: &Node,
        key: &Field,
        value: Id,
    ) -> Option<(&'a Contract, &'a attached::UnaryInstance)> {
        let Field::Name(name) = key else { return None };
        let (role, contract) = self.d.attached.signature(name, field)?;
        if role.unary.is_none() || contract.projected_pair || contract.wrapper.is_some() {
            return None;
        }
        let instance = self.g.closed_instance(value, role)?;
        if !uncontested(self.d, name, field)
            || self.d.local_library_field(name, field)
            || self.d.attached.inherited(&role.name).next().is_some()
            || self
                .schedule
                .frozen
                .contains_key(&(self.owner, field.text_range().start().into()))
        {
            return None;
        }
        Some((contract, instance))
    }
}

// All sites in the wave must agree before changing any graph edges.
// Prove absence of a structural competitor once for the whole name.
// Open receiver and key ports are NOT grounds for selecting an impl.
pub(super) fn uniform<'a>(
    d: &'a Driver<'_>,
    g: &Graph,
    dots: &[Dot],
    schedule: &Schedule,
) -> Option<(&'a Arc<Signature>, &'a Contract)> {
    let first = dots.first()?;
    let Field::Name(name) = &first.key else {
        return None;
    };
    let signature = d.attached.signature(name, &first.node)?;
    if first.index.is_some()
        || !uncontested(d, name, &first.node)
        || !g.spreads.is_empty()
        || !g.defaults.is_empty()
        || !g.pending_calls.is_empty()
        || dots.iter().any(|dot| {
            dot.key != first.key
                || dot.index.is_some()
                || g.field_writes.contains(&dot.result)
                || d.local_library_field(name, &dot.node)
                || schedule.frozen.contains_key(&dot.site)
        })
        || g.products.values().any(|p| p.contains_key(&first.key))
    {
        return None;
    }
    #[cfg(test)]
    tests::OPEN.update(|n| n + dots.len());
    Some(signature)
}

// Reject even potentially visible competitors. Neither the result nor
// the number of implementations establishes priority over a field.
fn uncontested(d: &Driver<'_>, name: &str, site: &Node) -> bool {
    !matches!(
        name,
        "get" | "run" | "update" | "throw" | "debug" | "show" | "index"
    ) && !d.attached.projected_fields.contains(name)
        && !d.attached.fold_method(name, site)
        && d.fold_default(name, site).is_none()
        && d.attached.arithmetic(name, site).is_none()
        && d.methods.named(name).next().is_none()
        && !d
            .interfaces
            .as_ref()
            .is_some_and(|all| all.has_method(name))
        && !d.effects.catalog.has_method(name)
}

#[cfg(test)]
pub(super) mod tests;
