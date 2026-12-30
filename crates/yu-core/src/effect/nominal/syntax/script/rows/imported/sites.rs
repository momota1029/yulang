//! Recover every changed site from one preorder walk of the same body.
//! Plans on a parameter or a different declaration disqualify the record.
use super::*;
use crate::effect::nominal::syntax::script::product::record_literal;
use graph::representations::portable::Sent;

pub(in super::super) struct Counts {
    other: usize,
    numeric: usize,
    plans: usize,
    arguments: usize,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Sites(Vec<Decision>);

#[derive(serde::Serialize, serde::Deserialize)]
struct Decision {
    index: u32,
    base: Option<Base>,
    call: Option<bool>,
    sent: Option<Sent>,
}

#[derive(Default)]
pub(super) struct Plans {
    numeric: Vec<(Node, Base)>,
    calls: Vec<(Node, bool)>,
    arguments: Vec<(Node, Received)>,
}

impl Sites {
    pub(super) fn capture(
        f: &Definition,
        decisions: &Decisions,
        before: Counts,
        targets: &Targets<'_>,
    ) -> Option<Self> {
        let after = decisions.counts();
        if after.other != before.other {
            return None;
        }
        let mut numeric = after.numeric.checked_sub(before.numeric)?;
        let mut plans = after.plans.checked_sub(before.plans)?;
        let mut arguments = after.arguments.checked_sub(before.arguments)?;
        let mut saved = Vec::new();
        let mut records = rustc_hash::FxHashSet::default();
        for (i, node) in f.body.descendants().enumerate() {
            // A field label has the same tail as a call. Only recognize
            // the direct statement of an actual record (§4.3). A nested
            // colon in its value still requires an ordinary call target.
            if targets.is_empty()
                && node.kind() == K::BracedStatementBlockExpression
                && record_literal(&node)
            {
                records.insert(node.clone());
            }
            if matches!(
                node.kind(),
                K::FieldTail
                    | K::IndexTail
                    | K::PathTail
                    | K::LambdaExpression
                    | K::CatchExpression
                    | K::BindingStatement
            ) || (targets.is_empty()
                && match node.kind() {
                    K::CallTail | K::MlArgument => true,
                    K::ColonApplicationTail => !node
                        .parent()
                        .and_then(|chain| chain.parent())
                        .filter(|stmt| stmt.kind() == K::Statement)
                        .and_then(|stmt| stmt.parent())
                        .is_some_and(|block| records.contains(&block)),
                    _ => false,
                })
            {
                return None;
            }
            let mut base = None;
            let mut call = None;
            let mut sent = None;
            if numeric != 0
                && let Some(&b) = decisions.representations.get(&node)
            {
                if !matches!(b, Base::Float | Base::Rat) {
                    return None;
                }
                numeric -= 1;
                base = Some(b);
            }
            if plans != 0
                && let Some(&plan) = decisions.call_plans.get(&node)
            {
                plans -= 1;
                call = Some(plan);
            }
            if arguments != 0
                && let Some(args) = decisions.representation_calls.get(&node)
            {
                arguments -= 1;
                sent = Some(Sent::capture(args, &node, targets)?);
            }
            if base.is_some() || call.is_some() || sent.is_some() {
                saved.push(Decision {
                    index: u32::try_from(i).ok()?,
                    base,
                    call,
                    sent,
                });
            }
        }
        (numeric == 0 && plans == 0 && arguments == 0).then_some(Self(saved))
    }

    pub(super) fn restore(self, f: &Definition, targets: &Targets<'_>) -> Option<Plans> {
        let mut plans = Plans::default();
        let mut body = f.body.descendants().enumerate();
        for Decision {
            index,
            base,
            call,
            sent,
        } in self.0
        {
            let (_, node) = body.find(|(i, _)| *i == index as usize)?;
            if let Some(b) = base {
                if !matches!(b, Base::Float | Base::Rat) {
                    return None;
                }
                plans.numeric.push((node.clone(), b));
            }
            if let Some(plan) = call {
                plans.calls.push((node.clone(), plan));
            }
            if let Some(args) = sent {
                let restored = args.restore(&node, targets)?;
                plans.arguments.push((node, restored));
            }
        }
        Some(plans)
    }
}

impl Plans {
    pub(super) fn install(self, decisions: &mut Decisions) {
        decisions.representations.extend(self.numeric);
        decisions.call_plans.extend(self.calls);
        decisions.representation_calls.extend(self.arguments);
    }
}

impl Decisions {
    // All imported definitions have fresh syntax. Any new site grows
    // one of the tables. Keep this exhaustive as decisions are added.
    pub(super) fn counts(&self) -> Counts {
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
        let other = construction_casts.len()
            + result_members.len()
            + local_groups.len()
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
            + fixed_roles.len()
            + display_plans.len()
            + keyed_plans.len()
            + operand_plans.len()
            + callback_inputs.len()
            + receiver_plans.len()
            + reference_keys.borrow().len()
            + numbers.len()
            + lambdas.len();
        Counts {
            other,
            numeric: representations.len(),
            plans: call_plans.len(),
            arguments: representation_calls.len(),
        }
    }
}
