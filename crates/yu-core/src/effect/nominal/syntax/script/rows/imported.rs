//! ModuleInterfaceCache.Publication.local_exact. Restore the entire group
//! or solve normally. The linker and checker still handle the client.
use super::*;
use crate::effect::nominal::syntax::modules::Link;
use portable::Scalar;

#[derive(serde::Serialize, serde::Deserialize)]
struct Record {
    source: usize,
    position: Option<usize>,
    offset: u32,
    scheme: Scalar,
}

impl Driver<'_> {
    pub(in super::super) fn check_imported(
        &mut self,
        group: &[Rc<Definition>],
        batch: &mut cache::Functions,
    ) -> Option<Check<()>> {
        let link = self.link?;
        if group.is_empty()
            || self.stored.active()
            || !self.casts.is_empty()
            || self.selections.is_some()
            || !self.decisions.reference_keys.borrow().is_empty()
            || !group
                .iter()
                .all(|f| f.unbound_module_function() && !f.recursive.get())
        {
            return None;
        }

        if let Some(schemes) = batch.load(group.len(), |i, record: Record| {
            record.restore(link, &group[i])
        }) {
            for (f, scheme) in group.iter().zip(schemes) {
                assert!(f.inferred.set(Arc::new(scheme)).is_ok());
            }
            return Some(Ok(()));
        }

        let before = self.decisions.size();
        if let Err(error) = self.infer_linked_rows(group, None) {
            return Some(Err(error));
        }
        // Additional site evidence requires its own relocatable format.
        if self.arrays.is_empty() && !self.stored.active() && before == self.decisions.size() {
            batch.stage(group.iter().map(|f| Record::capture(link, f)));
        }
        Some(Ok(()))
    }
}

impl Record {
    fn capture(link: &Link, f: &Definition) -> Option<Self> {
        if f.recursive.get()
            || f.lifted.get().is_some()
            || f.body.descendants().any(|n| {
                matches!(
                    n.kind(),
                    K::FieldTail
                        | K::IndexTail
                        | K::CallTail
                        | K::MlArgument
                        | K::ColonApplicationTail
                        | K::PathTail
                        | K::LambdaExpression
                        | K::CatchExpression
                        | K::BindingStatement
                )
            })
        {
            return None;
        }
        let source = link.source_id(&f.body);
        let file = &link.sources.get(source.checked_sub(1)?)?.1;
        Some(Self {
            source,
            position: f.position,
            offset: f.body.text_range().start().into(),
            scheme: Scalar::capture(f.inferred.get()?, Some(file))?,
        })
    }

    fn restore(self, link: &Link, f: &Definition) -> Option<Scheme> {
        if self.source != link.source_id(&f.body)
            || self.position != f.position
            || self.offset != u32::from(f.body.text_range().start())
        {
            return None;
        }
        let file = &link.sources.get(self.source.checked_sub(1)?)?.1;
        self.scheme.restore(Some(file))
    }
}

impl Decisions {
    // All imported definitions have fresh syntax. Any new site grows
    // one of the tables. Keep this exhaustive as decisions are added.
    fn size(&self) -> usize {
        let Self {
            construction_casts,
            result_members,
            local_groups,
            call_plans,
            field_checks,
            reference_checks,
            enum_lists,
            top_lists,
            top_cells,
            binding_arrows,
            float_cells,
            column_plans,
            buffered_plans,
            method_plans,
            representations,
            fixed_roles,
            representation_calls,
            display_plans,
            keyed_plans,
            operand_plans,
            callback_inputs,
            receiver_plans,
            reference_keys,
            numbers,
            lambdas,
        } = self;
        construction_casts.len()
            + result_members.len()
            + local_groups.len()
            + call_plans.len()
            + field_checks.len()
            + reference_checks.len()
            + enum_lists.len()
            + top_lists.len()
            + top_cells.len()
            + binding_arrows.len()
            + float_cells.len()
            + column_plans.len()
            + buffered_plans.len()
            + method_plans.len()
            + representations.len()
            + fixed_roles.len()
            + representation_calls.len()
            + display_plans.len()
            + keyed_plans.len()
            + operand_plans.len()
            + callback_inputs.len()
            + receiver_plans.len()
            + reference_keys.borrow().len()
            + numbers.len()
            + lambdas.len()
    }
}
