//! Intern the interfaces of independently inferred, fresh first-order
//! functions. Keep port numbers verbatim, including repeated occurrences.
//! A missed match costs a solve. Never approximate a match with printed
//! types or discard evidence from an unrecognized scheme.
use super::*;

#[derive(PartialEq, Eq, Hash)]
pub(super) struct Interface {
    stages: Vec<Stage>,
    result: (Vec<Id>, Bound),
    requirements: Vec<RequirementKey>,
}

#[derive(PartialEq, Eq, Hash)]
struct Stage {
    input: (Id, Option<Bound>),
    last: Option<Last>,
    result: Vec<Emission>,
    repeated: Box<[usize]>,
}

#[derive(PartialEq, Eq, Hash)]
enum Emission {
    Concrete(Operation),
    Variable(Id, Transport, Vec<Key>),
}

#[derive(PartialEq, Eq, Hash)]
struct RequirementKey {
    inputs: Vec<Id>,
    item: Id,
    key: Option<RoleKey>,
}

#[derive(PartialEq, Eq, Hash)]
struct RoleKey {
    explicit: bool,
    nominal: Option<(Nominal, Arc<str>, Option<Identity<attached::Layout>>)>,
    declaration: Option<Identity<attached::Signature>>,
    rows: Vec<(usize, Id)>,
    vars: Vec<Id>,
    lower: Bound,
}

impl Interface {
    pub(super) fn read(s: &Scheme) -> Option<Self> {
        if s.stored.is_some()
            || s.captures.is_some()
            || s.template.is_some()
            || s.has_origins
            || !s.demands.is_empty()
            || !s.error_lifts.is_empty()
            || !s.pure_rows.is_empty()
            || !s.callback_sources.is_empty()
            || !s.fresh_callbacks.is_empty()
            || !s.arithmetic.is_empty()
            || !s.displays.is_empty()
        {
            return None;
        }
        let mut ty = &s.ty;
        let mut stages = Vec::new();
        while let Ty::Arrow(arg, row, rest) = ty {
            let Ty::Input(id, bound) = **arg else {
                return None;
            };
            let ArrowRows {
                last,
                replay: None,
                arguments,
                named_input: false,
                result,
                families,
                packets,
                repeated,
                suffixes,
            } = row
            else {
                return None;
            };
            if !arguments.is_empty()
                || !families.is_empty()
                || !packets.is_empty()
                || !suffixes.is_empty()
            {
                return None;
            }
            // Complex plans can share large suffixes. Do not expand them
            // to form a key, even if they happen to have equal outputs.
            let result = result
                .iter()
                .map(|atom| match atom {
                    Atom::Op(op, None) => Some(Emission::Concrete(op.clone())),
                    Atom::Return(i, how, removed, None) => {
                        Some(Emission::Variable(*i, *how, removed.clone()))
                    }
                    _ => None,
                })
                .collect::<Option<_>>()?;
            stages.push(Stage {
                input: (id, bound),
                last: *last,
                result,
                repeated: repeated.clone(),
            });
            ty = rest;
        }
        let Ty::Output(ids, lower) = ty else {
            return None;
        };
        let mut requirements = Vec::with_capacity(s.elements.len());
        for element in &s.elements {
            let Element {
                inputs,
                receiver: None,
                key,
                item,
                upper: None,
            } = element
            else {
                return None;
            };
            let key = match key {
                None => None,
                Some(IndexKey {
                    explicit,
                    consumed,
                    nominal,
                    member: None,
                    declaration,
                    rows,
                    vars,
                    lower,
                }) if consumed.is_empty() => {
                    let nominal = nominal.as_ref().map(
                        |Head {
                             owner,
                             name,
                             layout,
                         }| {
                            (*owner, name.clone(), layout.clone().map(Identity))
                        },
                    );
                    Some(RoleKey {
                        explicit: *explicit,
                        nominal,
                        declaration: declaration.clone().map(Identity),
                        rows: rows.clone(),
                        vars: vars.clone(),
                        lower: *lower,
                    })
                }
                _ => return None,
            };
            requirements.push(RequirementKey {
                inputs: inputs.clone(),
                item: *item,
                key,
            });
        }
        Some(Self {
            stages,
            result: (ids.clone(), *lower),
            requirements,
        })
    }
}
