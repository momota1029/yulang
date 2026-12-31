//! §4.2. An ordinary signature must assign one kind to each of its
//! explicitly written variables, even without a demanded specialization.
use super::*;
mod nominal;
pub(super) use nominal::{Facts, infer};

#[derive(Clone, Copy)]
enum Sort {
    Value = 0,
    Row = 1,
}

impl Sort {
    fn bit(self) -> u8 {
        1 << self as u8
    }

    fn name(self) -> &'static str {
        match self {
            Self::Value => "Type",
            Self::Row => "Row",
        }
    }
}

struct Witness {
    site: Node,
    range: std::ops::Range<usize>,
}

// A new scope for each ordinary callable, never for an entire file or its
// local bodies. Retain only the first occurrence of each definite kind.
#[derive(Default)]
pub(in super::super) struct WrittenKinds {
    names: rustc_hash::FxHashMap<String, [Option<Witness>; 2]>,
}

impl WrittenKinds {
    fn record(&mut self, site: &Node, sort: Sort) {
        let Some(t) = variable_token(site) else {
            return;
        };
        let range: std::ops::Range<usize> = t.text_range().into();
        let slots = self.names.entry(t.text().to_owned()).or_default();
        let slot = &mut slots[sort as usize];
        if slot.as_ref().is_none_or(|w| range.start < w.range.start) {
            *slot = Some(Witness {
                site: site.clone(),
                range,
            });
        }
    }

    // Only declaration parameters survive the end of a field. Other
    // names are freshly quantified by the next field, even if spelt alike.
    pub(super) fn structure(d: &Driver<'_>, shape: &attached::Shape) -> Check<()> {
        let formals: rustc_hash::FxHashSet<_> =
            shape.variables().map(|(name, _)| name.as_str()).collect();
        let mut shared = Self::default();
        for (key, _) in &shape.ordered {
            let mut field = Self::default();
            field.observe(d, &shape.types[key]);
            field.check(d)?;
            for (name, slots) in field.names {
                if !formals.contains(name.as_str()) {
                    continue;
                }
                let common = shared.names.entry(name).or_default();
                for (target, source) in common.iter_mut().zip(slots) {
                    if target.is_none() {
                        *target = source;
                    }
                }
            }
        }
        shared.check(d)
    }

    // Walk only positions whose kinds are fixed by the written shape.
    // An arbitrary type argument may instead have Row or a higher kind.
    pub(in super::super) fn observe(&mut self, d: &Driver<'_>, root: &Node) {
        walk(
            d,
            root,
            Sort::Value,
            |node, kind| self.record(node, kind),
            |slot, _, intrinsic| {
                intrinsic | d.attached.kinds.written.get(&slot).copied().unwrap_or(0)
            },
        );
    }

    pub(in super::super) fn check(&self, d: &Driver<'_>) -> Check<()> {
        let conflict = self
            .names
            .values()
            .filter_map(|slots| {
                let [Some(value), Some(row)] = slots else {
                    return None;
                };
                Some(if value.range.start < row.range.start {
                    (value, row, Sort::Value, Sort::Row)
                } else {
                    (row, value, Sort::Row, Sort::Value)
                })
            })
            .min_by_key(|(_, second, _, _)| second.range.start);
        if let Some((first, second, actual, expected)) = conflict {
            let mut diag = error(
                &second.site,
                Cause::InconsistentKinds {
                    expected: expected.name().into(),
                    actual: actual.name().into(),
                    first: first.range.clone(),
                },
            );
            diag.range = second.range.clone();
            return Err(d.locate(&second.site, diag));
        }
        Ok(())
    }
}

fn variable_token(site: &Node) -> Option<yu_syntax::SyntaxToken> {
    if !has_tokens(site, [K::SigilIdentifier]) {
        return None;
    }
    tokens(site)
        .next()
        .filter(|t| t.kind() == K::SigilIdentifier && t.text().starts_with('\''))
}

fn row_argument(site: &Node, record: &mut impl FnMut(&Node, Sort)) {
    let group = product::transparent_type_group(site, false);
    let row = group.as_ref().unwrap_or(site);
    if row.first_child().is_none() {
        record(row, Sort::Row);
    }
}

fn row_variables(row: &Node, record: &mut impl FnMut(&Node, Sort)) {
    for item in row
        .children()
        .filter(|n| n.kind() == K::TypeExpression && n.first_child().is_none())
    {
        record(&item, Sort::Row);
    }
}

type Slot = (Constructor, usize);
fn walk(
    d: &Driver<'_>,
    root: &Node,
    sort: Sort,
    mut record: impl FnMut(&Node, Sort),
    mut argument: impl FnMut(Slot, &Node, u8) -> u8,
) {
    let mut pending = smallvec::SmallVec::<[Node; 8]>::new();
    if let Sort::Row = sort {
        row_argument(root, &mut record);
        return;
    }
    pending.push(root.clone());
    while let Some(ty) = pending.pop() {
        let mut args = arguments(&ty);
        let first = args.next();
        if first.is_none()
            && ty
                .children()
                .all(|n| matches!(n.kind(), K::BracketRow | K::TypeArrowTail))
        {
            record(&ty, Sort::Value);
        }
        for child in ty.children() {
            match child.kind() {
                K::BracketRow => row_variables(&child, &mut record),
                K::TypeArrowTail => {
                    for part in child.children() {
                        match part.kind() {
                            // A postfix row on an arrow's input may
                            // live in the arrow tail itself.
                            K::BracketRow => row_variables(&part, &mut record),
                            K::TypeExpression => pending.push(part),
                            _ => (),
                        }
                    }
                }
                K::ParenthesizedTypeGroup if first.is_none() => {
                    pending.extend(child.children().filter(|n| n.kind() == K::TypeExpression));
                }
                K::PolymorphicVariantType if first.is_none() => {
                    pending.extend(
                        child
                            .children()
                            .filter_map(|tag| symbols::payload(&tag).ok().flatten()),
                    );
                }
                K::NamedRecordType if first.is_none() => {
                    // §4.3: later fields hidden by an earlier required
                    // field do not constrain the visible record type.
                    // Keep the existing name-resolution walk intact.
                    let mut required = rustc_hash::FxHashSet::default();
                    for field in child.children().filter(|n| n.kind() == K::TypeRecordField) {
                        let Ok((name, optional)) = product::field_name(&field) else {
                            continue;
                        };
                        if required.contains(&name) {
                            continue;
                        }
                        if !optional {
                            required.insert(name);
                        }
                        if let Ok(payload) = one(&field, K::TypeExpression) {
                            pending.push(payload);
                        }
                    }
                }
                _ => (),
            }
        }
        if let Some(arg) = first {
            let output_row = ty.first_child().is_some_and(|n| n.kind() == K::BracketRow);
            if let Some((row, value)) = d.reference_argument_prefix(&ty, output_row, true) {
                row_argument(&row, &mut record);
                pending.push(value);
                continue;
            }
            // Direct payloads are intrinsic; compound payloads contribute
            // precisely the kinds witnessed in their declaration's fields.
            if let Some(owner) = direct_enum_owner(d, &ty)
                && let slots = d.types.direct_enum_values(owner)
                && written_arity(d, &ty) == Some(slots.len())
            {
                for (slot, (arg, &value)) in arguments(&ty).zip(slots).enumerate() {
                    let bits = argument((Constructor::Enum(owner), slot), &arg, u8::from(value));
                    if bits & Sort::Row.bit() != 0 {
                        row_argument(&arg, &mut record);
                    }
                    if bits & Sort::Value.bit() != 0 {
                        pending.push(arg);
                    }
                }
                continue;
            }
            if args.next().is_none() && standard_list_head(d, &ty) {
                pending.push(arg);
            } else if let Some((name, layout)) = structure_application(d, &ty) {
                let shape = d.shapes.get(name);
                for (slot, arg) in arguments(&ty).enumerate() {
                    let intrinsic = if layout.has_direct_value_parameter(slot)
                        || shape.is_some_and(|s| s.unused_struct_formal(slot))
                    {
                        Sort::Value.bit()
                    } else {
                        0
                    };
                    let bits = argument((Constructor::Structure(layout.id), slot), &arg, intrinsic);
                    if bits & Sort::Row.bit() != 0 {
                        row_argument(&arg, &mut record);
                    }
                    if bits & Sort::Value.bit() != 0 {
                        pending.push(arg);
                    }
                }
            }
        }
    }
}

// The ordinary constructor recognizer accepts some builtin spellings before
// checking lexical owners. A direct payload witness must select the actual
// declaration even when a local enum has one of those spellings.
fn direct_enum_owner(d: &Driver<'_>, ty: &Node) -> Option<usize> {
    let mut name = identifier(ty).ok()?;
    for part in ty.children().filter(|n| n.kind() == K::TypePathTail) {
        name.push_str("::");
        name.push_str(&identifier(&part).ok()?);
    }
    let scope = d.types_at(ty);
    if scope.aliases.contains_at(ty, &name)
        || d.attached.aliases.applied_at(ty).is_some()
        || d.link.is_some_and(|link| {
            link.applied_structure_annotation(ty).is_some() || link.endpoint_structure(ty).is_some()
        })
        || d.link.is_none_or(|link| link.flat)
            && d.attached
                .layouts
                .contains_key(d.annotated_layout(ty, &name))
    {
        return None;
    }
    if let Some(owner) = scope.family(&name, ty).ok()? {
        return Some(owner);
    }
    // Standard companion paths may not have a name in the script's scope.
    // The existing shadow-aware path recognizer distinguishes those paths
    // from a user declaration of the module std.
    if let Some((owner, _)) = d.qualified_opt_annotation(ty) {
        Some(owner)
    } else if d.standard_type_path(ty, ["data", "result", "result"], true) {
        d.lib.exports.owner("result")
    } else {
        None
    }
}
