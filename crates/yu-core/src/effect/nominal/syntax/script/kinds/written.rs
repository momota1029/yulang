//! §4.2. An ordinary signature must assign one kind to each of its
//! explicitly written variables, even without a demanded specialization.
use super::*;

#[derive(Clone, Copy)]
enum Sort {
    Value = 0,
    Row = 1,
}

impl Sort {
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
        if !has_tokens(site, [K::SigilIdentifier]) {
            return;
        }
        let Some(t) = tokens(site)
            .next()
            .filter(|t| t.kind() == K::SigilIdentifier && t.text().starts_with('\''))
        else {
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

    fn record_row(&mut self, row: &Node) {
        for item in row.children().filter(|n| n.kind() == K::TypeExpression) {
            // A named effect's type arguments are not row variables.
            // Leave applied/associated rows to their resolved checker.
            if item.first_child().is_none() {
                self.record(&item, Sort::Row);
            }
        }
    }

    // Walk only positions whose kinds are fixed by the written shape.
    // Constructor arguments may have Row or a higher kind; don't treat an
    // arbitrary TypeApplyArgument as a value just because of its syntax.
    pub(in super::super) fn observe(&mut self, d: &Driver<'_>, root: &Node) {
        self.observe_in(d, root, false);
    }

    // Only declaration parameters survive the end of a field. Other
    // names are freshly quantified by the next field, even if spelt alike.
    pub(super) fn structure(d: &Driver<'_>, shape: &attached::Shape) -> Check<()> {
        let formals: rustc_hash::FxHashSet<_> =
            shape.variables().map(|(name, _)| name.as_str()).collect();
        let mut shared = Self::default();
        for (key, _) in &shape.ordered {
            let mut field = Self::default();
            field.observe_in(d, &shape.types[key], true);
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

    fn observe_in(&mut self, d: &Driver<'_>, root: &Node, field: bool) {
        let mut pending = smallvec::SmallVec::<[Node; 8]>::new();
        pending.push(root.clone());
        while let Some(ty) = pending.pop() {
            let mut args = arguments(&ty);
            let first = args.next();
            if first.is_none()
                && ty
                    .children()
                    .all(|n| matches!(n.kind(), K::BracketRow | K::TypeArrowTail))
            {
                self.record(&ty, Sort::Value);
            }
            for child in ty.children() {
                match child.kind() {
                    K::BracketRow => self.record_row(&child),
                    K::TypeArrowTail => {
                        for part in child.children() {
                            match part.kind() {
                                // A postfix row on an arrow's input may
                                // live in the arrow tail itself.
                                K::BracketRow => self.record_row(&part),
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
                    let row = product::transparent_type_group(&row, false).unwrap_or(row);
                    if row.first_child().is_none() {
                        self.record(&row, Sort::Row);
                    }
                    pending.push(value);
                    continue;
                }
                if field
                    && matches!(Constructor::at(d, &ty), Some(Constructor::Enum(i))
                        if d.lib.exports.owner("result") == Some(i))
                    && arguments(&ty).count() == 2
                {
                    pending.extend(arguments(&ty));
                    continue;
                }
                if args.next().is_none() && standard_list_head(d, &ty) {
                    pending.push(arg);
                } else {
                    for actual in direct_value_arguments(d, &ty) {
                        if actual.first_child().is_none() {
                            self.record(&actual, Sort::Value);
                        }
                    }
                }
            }
        }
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
