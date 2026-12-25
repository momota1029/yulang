//! §2.1, §3.4, §3b.1, §4.2, §4.6. A written argument type fixes the public domain,
//! even when a function is unused or is later passed at a smaller domain.
use super::super::branch::decision::pattern::Atom;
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
    pub(super) fn check_annotated_formals(&self, item: &Node) -> Check<()> {
        super::super::surface::visit_selected(
            item,
            |kind, _| kind == K::PatternTypeAnnotation,
            |annotation, _| {
                let Some(pat) = whole_formal(&annotation) else {
                    return Ok(());
                };
                let Ok(bindings::BindingShape {
                    head,
                    annotation: Some(ty),
                    aliases,
                }) = bindings::BindingShape::read_parameter(&pat)
                else {
                    return Ok(());
                };
                // Only a written, inhabited scalar domain. Simple aliases
                // use the same lexical scalar resolution as annotations;
                // an unresolved alias or a compound type is not classified
                // by its spelling.
                if !aliases.is_empty() || !super::super::aliases::atomic(&ty) {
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
