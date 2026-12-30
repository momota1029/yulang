//! §2.1, §3.4, §3b.1, §3b.5, §4.2, §4.6. A written argument type fixes the public domain,
//! even when a function is unused or is later passed at a smaller domain.
use super::super::branch::decision::pattern::{Atom, ungroup};
use super::*;

mod presence;

// Grouping is transparent, but a tuple component, record field, or
// alternative is not a whole parameter. An uninhabited sibling could
// make even a literal in a product vacuously total.
fn containing_formal(mut pat: Node) -> Option<(Node, bool)> {
    let mut whole = true;
    loop {
        let parent = pat.parent()?;
        match parent.kind() {
            K::ParenthesizedPattern => {
                whole &= !product::comma(&parent);
                pat = parent.parent().filter(|n| n.kind() == K::Pattern)?;
            }
            K::RecordPatternField => {
                whole = false;
                pat = parent
                    .parent()
                    .filter(|n| n.kind() == K::RecordPattern)?
                    .parent()
                    .filter(|n| n.kind() == K::Pattern)?;
            }
            K::LambdaExpression => return Some((pat, whole)),
            K::PatternCallTail | K::PatternMlApplicationTail => {
                let name = parent.parent().filter(|n| n.kind() == K::Pattern)?;
                let header = name.parent().filter(|n| n.kind() == K::BindingHeader)?;
                if header
                    .parent()
                    .is_some_and(|n| n.kind() == K::BindingStatement)
                {
                    return Some((pat, whole));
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
                let Some(local) = annotation.parent().filter(|n| n.kind() == K::Pattern) else {
                    return Ok(());
                };
                let Some((formal, whole)) = containing_formal(local.clone()) else {
                    return Ok(());
                };
                let pat = if whole { &formal } else { &local };
                let Ok(bindings::BindingShape {
                    head,
                    annotation: Some(ty),
                    aliases: _,
                }) = bindings::BindingShape::read_parameter(pat)
                else {
                    return Ok(());
                };
                self.check_record_formal_defaults(&head, &ty)?;
                // Only written, inhabited scalar and unit domains.
                // Simple aliases use the same lexical resolution as the
                // annotations; an unresolved alias or a compound type
                // is not classified by its spelling.
                // §3b.1: an as-pattern binds the original subject, not a
                // different set of matches. Aliases do not make a literal
                // or finite range total. Keep the same whole-domain check.
                if !whole {
                    return Ok(());
                }
                let ty = if super::super::aliases::atomic(&ty) {
                    ty
                } else {
                    // Unit is the sole empty product, not a scalar
                    // register. Strip grouping only for this extension.
                    let ty = super::super::aliases::ungroup_source(ty);
                    if !self.types_at(&ty).aliases.unit(&ty) {
                        return Ok(());
                    }
                    ty
                };
                let types = self.types_at(&ty);
                if let Some(name) = plain_identifier(&ty) {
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
                    if Base::from_name(target).is_none()
                        && !(target == "unit" && types.aliases.unit(&ty))
                    {
                        return Ok(());
                    }
                } else if !types.aliases.unit(&ty)
                    || super::super::aliases::written_name(&ty).is_some()
                {
                    // Only the literal empty tuple type has no type name.
                    // Leave qualified names to their own resolution.
                    return Ok(());
                }
                // The tests below cover neither all values of a scalar
                // nor the sole inhabitant of unit. The unit pattern itself
                // is not among them.
                let refutable = match head.kind() {
                    K::IntegerPattern => true,
                    K::RangePattern => matches!(
                        Atom::read(types, &head),
                        Ok(Atom::Int { lo: Some(_), .. } | Atom::Int { hi: Some(_), .. })
                    ),
                    K::StringLiteral => super::super::plain_string(&head).is_ok(),
                    K::IdentifierPattern => plain_identifier(&head).is_some_and(|word| {
                        if matches!(word, "true" | "false") {
                            !types.opens_constructor(word)
                                && !self.lib.exports.opens_constructor(word)
                        } else {
                            // §3b.2: a visible nullary constructor tests
                            // a nominal value; a name with a payload can
                            // still be bound when written without one.
                            let scope = self.types_at(&head);
                            matches!(scope.resolve(&head, None), Ok(Some(key)) if !scope.unary(key))
                        }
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
