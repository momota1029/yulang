//! Intern the interfaces of independently inferred, fresh first-order
//! functions. Keep port numbers verbatim, including repeated occurrences.
//! A missed match costs a solve. Never approximate a match with printed
//! types or discard evidence from an unrecognized scheme.
use super::*;

#[derive(PartialEq, Eq, Hash)]
pub(super) struct Interface {
    stages: Vec<((Id, Option<Bound>), RowKey)>,
    result: (Vec<Id>, Bound),
    requirements: Vec<RequirementKey>,
}

#[derive(PartialEq, Eq, Hash)]
pub(in super::super) struct RowKey {
    // Suspended blocks use the surrounding format when drawn.
    block_document: bool,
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
    lower: Bound,
    item: Id,
    key: Option<RoleKey>,
}

#[derive(PartialEq, Eq, Hash)]
struct RoleKey {
    collection: bool,
    explicit: bool,
    nominal: Option<(Nominal, Arc<str>, Option<Identity<attached::Layout>>)>,
    declaration: Option<Identity<attached::Signature>>,
    rows: Vec<(usize, Id)>,
    vars: Vec<Id>,
    lower: Bound,
}

impl RowKey {
    pub(in super::super) fn read(row: &ArrowRows) -> Option<Self> {
        let ArrowRows {
            block_document,
            output_record_presence: None,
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

        Some(Self {
            block_document: *block_document,
            last: *last,
            result,
            repeated: repeated.clone(),
        })
    }
}

impl Interface {
    pub(super) fn read(s: &Scheme) -> Option<Self> {
        if s.forwarding.is_some()
            || s.saved.is_some()
            || s.dispatch.is_some()
            || s.value_record_presence.is_some()
            || s.stored.is_some()
            || s.captures.is_some()
            || s.template.is_some()
            || s.has_origins
            || !s.demands.is_empty()
            || !s.error_lifts.is_empty()
            || !s.pure_rows.is_empty()
            || !s.callback_sources.is_empty()
            || !s.fresh_callbacks.is_empty()
            || !s.scalar_bindings.is_empty()
            || !s.orders.is_empty()
            || !s.arithmetic.is_empty()
            || s.higher.is_some()
            || s.constructor_demands.is_some()
            || s.result_requirements.is_some()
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
            stages.push(((id, bound), RowKey::read(row)?));
            ty = rest;
        }
        let Ty::Output(ids, lower) = ty else {
            return None;
        };
        let mut requirements = Vec::with_capacity(s.elements.len());
        for element in s.elements.iter() {
            let Element {
                inputs,
                lower: owner_lower,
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
                    collection,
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
                        collection: *collection,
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
                lower: *owner_lower,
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

#[test]
fn equal_rows_with_different_block_provenance_have_distinct_keys() {
    let mut row = ArrowRows {
        block_document: false,
        output_record_presence: None,
        last: None,
        replay: None,
        arguments: Box::default(),
        named_input: false,
        result: Vec::new(),
        families: Box::default(),
        packets: Box::default(),
        repeated: Box::default(),
        suffixes: Box::default(),
    };
    let ordinary = RowKey::read(&row).unwrap();
    row.block_document = true;
    let block = RowKey::read(&row).unwrap();
    assert!(block != ordinary);
}
