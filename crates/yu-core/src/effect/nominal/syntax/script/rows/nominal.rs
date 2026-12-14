//! Recover the same unary scheme on the ordered compiler path.
//! The private tag column and nullary dummy arguments are never
//! evidence for the payload's lower or upper bound.
use super::super::super::declarations;
use super::*;
use exports::Projection;

impl Scheme {
    pub(in super::super) fn nominal(
        projection: &Projection,
        types: &declarations::Scope,
        code: &Program,
    ) -> Option<Self> {
        let (owner, producer, upper, lower, forwards) = match projection {
            Projection::Function(i) => {
                let (owner, [_, item]) = code.named_result(*i)? else {
                    return None;
                };
                (owner, true, item.upper, item.lower, item.forwards)
            }
            Projection::Consumer(plan) if types.layout(plan.owner()).0 == 1 => {
                let mut upper = Union::ALL;
                let mut lower = Union::NEVER;
                let mut forwards = false;
                for (target, payload) in plan.payloads() {
                    let arm = code.signature(target)?;
                    lower = lower.join(arm.lower);
                    if payload {
                        upper = upper.meet(arm.upper);
                        forwards |= arm.forwards;
                    }
                }
                (plan.owner(), false, upper, lower, forwards)
            }
            _ => return None,
        };
        let head = Head {
            owner: Nominal::Enum(owner),
            layout: None,
            name: types.enum_name(owner).into(),
        };
        let input = Ty::Input(
            0,
            (upper.canonical() != Union::ALL.canonical()).then_some(Bound {
                scalars: upper,
                ..Bound::default()
            }),
        );
        let output = Ty::Output(
            if forwards { vec![0] } else { vec![] },
            Bound {
                scalars: lower,
                ..Bound::default()
            },
        );
        let (a, b) = if producer {
            (input, Ty::Enum(head, Box::new(output)))
        } else {
            (Ty::Enum(head, Box::new(input)), output)
        };
        Some(Self {
            #[cfg(test)]
            collector_report: None,
            #[cfg(test)]
            guard_report: None,
            #[cfg(test)]
            fold_report: None,
            #[cfg(test)]
            index_report: None,
            #[cfg(test)]
            loop_report: None,
            #[cfg(test)]
            state_report: None,
            callback_sources: Box::default(),
            fresh_callbacks: Box::default(),
            #[cfg(test)]
            reply_report: None,
            #[cfg(test)]
            exchange_report: None,
            #[cfg(test)]
            local_report: None,
            #[cfg(test)]
            family_report: None,
            #[cfg(test)]
            multiplicity_report: None,
            #[cfg(test)]
            guard_syntax: None,
            #[cfg(test)]
            callback_state: None,
            #[cfg(test)]
            transfers: None,
            #[cfg(test)]
            context_report: None,
            #[cfg(test)]
            sequence: None,
            #[cfg(test)]
            shared_report: None,
            #[cfg(test)]
            branches_report: None,
            #[cfg(test)]
            dictionary_report: None,
            #[cfg(test)]
            arithmetic_report: None,
            ty: Ty::Arrow(
                Box::new(a),
                ArrowRows {
                    last: None,
                    replay: None,
                    arguments: Box::default(),
                    result: vec![],
                    families: Box::default(),
                    repeated: Box::default(),
                    suffixes: Box::default(),
                },
                Box::new(b),
            ),
            elements: vec![],
            displays: vec![],
            arithmetic: vec![],
            stored: None,
            captures: None,
            has_origins: false,
            template: None,
        })
    }
}
