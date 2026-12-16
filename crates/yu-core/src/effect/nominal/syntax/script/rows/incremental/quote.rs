//! Quoted.edit_inference. A successful single text edit preserves all
//! embedded inputs and the declarations. Check that no stored evidence
//! would refer to positions or private state of the previous image.
use super::*;

#[derive(Clone)]
pub(super) struct Checked {
    name: String,
    scheme: Arc<Scheme>,
    // Unary dictionaries contain method ranges, which may have shifted
    // even though no declaration was edited.
    join: Option<Arc<attached::Signature>>,
}

fn document(item: &Node) -> Option<Node> {
    if item.kind() != K::BindingStatement {
        return None;
    }
    let body = item.last_child()?;
    let chain = one(&body, K::OperatorChain).ok()?;
    let lambda = one(&chain, K::LambdaExpression).ok()?;
    let doc = lambda.last_child()?;
    matches!(
        doc.kind(),
        K::InlineDocumentExpression | K::BlockDocumentExpression
    )
    .then_some(doc)
}

impl Checked {
    fn read(d: &Driver<'_>, item: &Node) -> Option<Self> {
        let (name, s) = d.stored.quote(item)?;
        let mut join = None;
        for e in &s.elements {
            let k = e.key.as_ref()?;
            if k.nominal.is_some() {
                return None;
            }
            let decl = k.declaration.as_ref()?;
            if decl.unary.is_some() {
                if !Arc::ptr_eq(decl, d.attached.join_inline()?.0) {
                    return None;
                }
                join = Some(decl.clone());
            }
        }
        Some(Self {
            name: name.clone(),
            scheme: s.clone(),
            join,
        })
    }

    fn valid(&self, d: &Driver<'_>) -> bool {
        self.join.as_ref().is_none_or(|sig| {
            d.attached
                .join_inline()
                .is_some_and(|(current, _)| current == sig)
        })
    }
}

impl Revision<'_> {
    pub(in super::super::super) fn check_root(
        &mut self,
        d: &mut Driver<'_>,
        item: &Node,
        index: usize,
    ) -> Check<()> {
        if !self.reuse_front || document(item).is_none() {
            return d.check_root(item, Some(index));
        }
        if self.same_inputs
            && let Some(old) = self.old.quotes.get(&index)
            && old.valid(d)
        {
            d.stored
                .reuse_quote(item, old.name.clone(), old.scheme.clone());
            self.next.quotes.insert(index, old.clone());
            self.stats.reused_quotes += 1;
            return Ok(());
        }
        let before = d.plan_count();
        d.check_root(item, Some(index))?;
        if before == d.plan_count()
            && let Some(checked) = Checked::read(d, item)
        {
            self.next.quotes.insert(index, checked);
        }
        Ok(())
    }
}
