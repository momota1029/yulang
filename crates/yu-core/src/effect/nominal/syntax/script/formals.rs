//! §2.1, §3.4, §4.2. A written argument type fixes the public domain,
//! even when a function is unused or is later passed at a smaller domain.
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
                // Only the explicitly written inhabited primitive domain.
                // Alias and compound annotations belong to type resolution;
                // a spelling alone cannot determine their value sets.
                if !aliases.is_empty() || ty.first_child().is_some() {
                    return Ok(());
                }
                let Some(name) = plain_identifier(&ty) else {
                    return Ok(());
                };
                let types = self.types_at(&ty);
                if types.aliases.contains_at(&ty, name)
                    || types.declared_type(name)
                    || self.attached.layouts.contains_key(name)
                    || self
                        .link
                        .is_some_and(|l| l.structure_annotation(&ty).is_some())
                {
                    return Ok(());
                }
                let refutable = match (name, head.kind()) {
                    ("int", K::IntegerPattern) => true,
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
