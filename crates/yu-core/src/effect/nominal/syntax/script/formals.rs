//! §2.1, §3.4, §3b.1, §3b.5, §4.2, §4.6. A written argument type fixes the public domain,
//! even when a function is unused or is later passed at a smaller domain.
use super::super::branch::decision::pattern::{Atom, ungroup};
use super::*;

// Grouping is transparent, but a tuple component, record field, or
// alternative is not a whole parameter. An uninhabited sibling could
// make even a literal in a product vacuously total.
fn whole_formal(annotation: &Node) -> Option<Node> {
    let mut pat = annotation.parent().filter(|n| n.kind() == K::Pattern)?;
    loop {
        let parent = pat.parent()?;
        match parent.kind() {
            K::ParenthesizedPattern if !product::comma(&parent) => {
                pat = parent.parent().filter(|n| n.kind() == K::Pattern)?;
            }
            K::LambdaExpression => return Some(pat),
            K::PatternCallTail | K::PatternMlApplicationTail => {
                let name = parent.parent().filter(|n| n.kind() == K::Pattern)?;
                let header = name.parent().filter(|n| n.kind() == K::BindingHeader)?;
                if header
                    .parent()
                    .is_some_and(|n| n.kind() == K::BindingStatement)
                {
                    return Some(pat);
                }
                return None;
            }
            _ => return None,
        }
    }
}

impl Driver<'_> {
    // §3b.5. Only the whole head of a value binding is inspected
    // here. An application at the outer level defines a function,
    // even when its name is also an opened constructor.
    fn check_destructuring(&self, head: &Node) -> Check<()> {
        let Some(pat) = head.parent().filter(|n| n.kind() == K::Pattern) else {
            return Ok(());
        };
        let Some(item) = pat
            .parent()
            .filter(|n| n.kind() == K::BindingHeader)
            .and_then(|header| header.parent())
            .filter(|n| n.kind() == K::BindingStatement)
        else {
            return Ok(());
        };
        if super::super::modules::function(&item) {
            return Ok(());
        }
        let pat = ungroup(&pat);
        let Some(first) = pat.first_child() else {
            return Ok(());
        };
        let refutable = match first.kind() {
            // The empty pattern misses nonempty lists. Any fixed
            // element misses the empty list. [..xs] binds every list.
            K::ListPattern => {
                first.first_child().is_none()
                    || first.children().any(|item| item.kind() == K::Pattern)
            }
            K::IdentifierPattern => matches!(
                self.nested_constructor(&pat),
                Ok(Some(patterns::Constructor { tag: Tag::Enum(key), .. }))
                    if self.types_at(&first).count(key.owner) > 1
            ),
            _ => false,
        };
        if refutable {
            return Err(self.locate(&pat, error(&pat, Cause::RefutableParameter)));
        }
        Ok(())
    }

    // §3b.3. A default on a written required field is illegal even
    // when no call ever omits it. The optional demand created by the
    // default must not be used as the declaration of the field.
    // Read only closed, directly written or resolved record annotations.
    // Spread and nested field types keep their existing checking paths.
    fn check_record_formal_defaults(&self, head: &Node, ty: &Node) -> Check<()> {
        if head.kind() != K::RecordPattern {
            return Ok(());
        }
        let ty = super::super::aliases::ungroup_source(ty.clone());
        let record = self.types_at(&ty).aliases.record(&ty, false).or_else(|| {
            has_tokens(&ty, [])
                .then(|| one(&ty, K::NamedRecordType).ok())
                .flatten()
        });
        let Some(record) = record else {
            return Ok(());
        };
        if record
            .children()
            .any(|n| n.kind() == K::RecordTypeSpreadItem)
        {
            return Ok(());
        }
        // Use the first visible declaration. Unknown fields are not
        // made required, and a later hidden declaration cannot decide
        // whether a default at this position is legal.
        let mut presence = HashMap::new();
        for field in record.children().filter(|n| n.kind() == K::TypeRecordField) {
            let Ok((name, optional)) = product::field_name(&field) else {
                continue;
            };
            presence.entry(name).or_insert(!optional);
        }
        for field in head
            .children()
            .filter(|n| n.kind() == K::RecordPatternField)
        {
            if field.children().any(|n| n.kind() == K::OperatorChain)
                && identifier(&field).is_ok_and(|name| presence.get(&name) == Some(&true))
            {
                return Err(self.locate(&field, mismatch(&field)));
            }
        }
        Ok(())
    }

    pub(super) fn check_binding_patterns(&self, item: &Node) -> Check<()> {
        super::super::surface::visit_selected(
            item,
            |kind, _| {
                matches!(
                    kind,
                    K::PatternTypeAnnotation | K::ListPattern | K::ParenthesizedPattern
                )
            },
            |annotation, _| {
                if annotation.kind() != K::PatternTypeAnnotation {
                    return self.check_destructuring(&annotation);
                }
                let Some(pat) = whole_formal(&annotation) else {
                    return Ok(());
                };
                let Ok(bindings::BindingShape {
                    head,
                    annotation: Some(ty),
                    aliases: _,
                }) = bindings::BindingShape::read_parameter(&pat)
                else {
                    return Ok(());
                };
                self.check_record_formal_defaults(&head, &ty)?;
                // Only a written, inhabited scalar domain. Simple aliases
                // use the same lexical scalar resolution as annotations;
                // an unresolved alias or a compound type is not classified
                // by its spelling.
                // §3b.1: an as-pattern binds the original subject, not a
                // different set of matches. Aliases do not make a literal
                // or finite range total. Keep the same whole-domain check.
                if !super::super::aliases::atomic(&ty) {
                    return Ok(());
                }
                let Some(name) = plain_identifier(&ty) else {
                    return Ok(());
                };
                let types = self.types_at(&ty);
                if types.declared_type(name)
                    || self.attached.layouts.contains_key(name)
                    || self
                        .link
                        .is_some_and(|l| l.structure_annotation(&ty).is_some())
                {
                    return Ok(());
                }
                let target = types.aliases.canonical_at(&ty, name);
                if target == name && types.aliases.contains_at(&ty, name) {
                    return Ok(());
                }
                let refutable = match (target, head.kind()) {
                    ("int", K::IntegerPattern) => true,
                    // The int domain is unbounded. A validated range with
                    // any finite endpoint necessarily misses an integer.
                    ("int", K::RangePattern) => matches!(
                        Atom::read(types, &head),
                        Ok(Atom::Int { lo: Some(_), .. } | Atom::Int { hi: Some(_), .. })
                    ),
                    ("str", K::StringLiteral) => super::super::plain_string(&head).is_ok(),
                    ("bool", K::IdentifierPattern) => plain_identifier(&head).is_some_and(|word| {
                        matches!(word, "true" | "false")
                            && !types.opens_constructor(word)
                            && !self.lib.exports.opens_constructor(word)
                    }),
                    _ => false,
                };
                if refutable {
                    return Err(self.locate(&head, error(&head, Cause::RefutableParameter)));
                }
                Ok(())
            },
        )
    }
}
