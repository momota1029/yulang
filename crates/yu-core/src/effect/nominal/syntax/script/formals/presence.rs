//! §3b.3. Compare defaults to the declaration at the same source path,
//! not to the optional field demand inferred from the default itself.
use super::*;
use crate::effect::nominal::syntax::aliases::ungroup_source;

impl Driver<'_> {
    pub(super) fn check_record_formal_defaults(&self, head: &Node, ty: &Node) -> Check<()> {
        if !matches!(head.kind(), K::RecordPattern | K::ParenthesizedPattern) {
            return Ok(());
        }
        let mut todo = vec![(head.clone(), ty.clone())];
        while let Some((head, ty)) = todo.pop() {
            let ty = ungroup_source(ty);
            let mut project = |pat: Node, ty: Node| {
                let Ok(shape) = bindings::BindingShape::read_parameter(&pat) else {
                    return;
                };
                // A local written view is visited at its own annotation.
                if shape.annotation.is_none()
                    && matches!(
                        shape.head.kind(),
                        K::RecordPattern | K::ParenthesizedPattern
                    )
                {
                    todo.push((shape.head, ty));
                }
            };
            if head.kind() == K::ParenthesizedPattern {
                // A trailing comma distinguishes a singleton product from grouping.
                let Ok(group) = one(&ty, K::ParenthesizedTypeGroup) else {
                    continue;
                };
                if !has_tokens(&ty, []) || !product::comma(&head) || !product::comma(&group) {
                    continue;
                }
                if head.children().all(|n| n.kind() == K::Pattern)
                    && group.children().all(|n| n.kind() == K::TypeExpression)
                    && head.children().count() == group.children().count()
                {
                    for (p, t) in head.children().zip(group.children()) {
                        project(p, t);
                    }
                }
                continue;
            }
            let Some(record) = self.types_at(&ty).aliases.record(&ty, false).or_else(|| {
                has_tokens(&ty, [])
                    .then(|| one(&ty, K::NamedRecordType).ok())
                    .flatten()
            }) else {
                continue;
            };
            if record
                .children()
                .any(|n| n.kind() == K::RecordTypeSpreadItem)
            {
                continue;
            }
            // Include only the first declaration of each label.
            let mut fields = HashMap::new();
            for f in record.children().filter(|f| f.kind() == K::TypeRecordField) {
                if let Ok((name, optional)) = product::field_name(&f) {
                    fields.entry(name).or_insert((optional, f));
                }
            }
            for field in head
                .children()
                .filter(|f| f.kind() == K::RecordPatternField)
            {
                let Some((optional, declared)) =
                    identifier(&field).ok().and_then(|name| fields.get(&name))
                else {
                    continue;
                };
                if field.children().any(|n| n.kind() == K::OperatorChain) {
                    if !optional {
                        return Err(self.locate(&field, mismatch(&field)));
                    }
                    // The nested value may come from the fallback rather than the
                    // declared field; do not pass its declaration through that join.
                } else if let (Ok(p), Ok(t)) =
                    (one(&field, K::Pattern), one(declared, K::TypeExpression))
                {
                    project(p, t);
                }
            }
        }
        Ok(())
    }
}
