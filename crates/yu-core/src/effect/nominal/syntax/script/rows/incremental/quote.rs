//! Quoted.edit_inference keeps all requests on a text splice.
//! Quoted.replace_demand also permits a scalar key change after
//! validating the same ports and role environment. Neither case
//! carries execution results across revisions.
use super::super::super::super::yumark::Leaf;
use super::*;
mod slots;
use slots::Slots;

#[derive(Clone)]
pub(super) struct Checked {
    name: String,
    scheme: Arc<Scheme>,
    slots: Option<Slots>,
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
    fn read(d: &Driver<'_>, item: &Node, doc: &Node, index: usize) -> Option<Self> {
        let (name, s) = d.stored.quote(item)?;
        let mut join = None;
        for e in s.elements.iter() {
            let k = e.key.as_ref()?;
            if k.nominal.is_some() {
                return None;
            }
            let decl = k.declaration.as_ref()?;
            if decl.unary.is_some() {
                if !Arc::ptr_eq(decl, d.attached.join_inline(item)?.0) {
                    return None;
                }
                join = Some(decl.clone());
            }
        }
        Some(Self {
            name: name.clone(),
            scheme: s.clone(),
            slots: Slots::read(d, item, doc, index)
                .and_then(|(x, keys)| x.matches(d, s, item, &keys).then_some(x)),
            join,
        })
    }

    fn revise(
        &self,
        d: &Driver<'_>,
        item: &Node,
        doc: &Node,
        index: usize,
    ) -> Option<(Self, usize)> {
        let old = self.slots.as_ref()?;
        let (slots, keys) = Slots::read(d, item, doc, index)?;
        let count = old.changes(&slots, &self.scheme, &keys)?;
        let scheme = if count == 0 {
            self.scheme.clone()
        } else {
            Requirements::rekey(&self.scheme, &keys)?
        };
        Some((
            Self {
                scheme,
                slots: Some(slots),
                ..self.clone()
            },
            count,
        ))
    }

    fn valid(&self, d: &Driver<'_>, item: &Node) -> bool {
        self.join.as_ref().is_none_or(|sig| {
            d.attached
                .join_inline(item)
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
        let Some(doc) = self.reuse_front.then(|| document(item)).flatten() else {
            return d.check_root(item, Some(index));
        };
        if let Some(old) = self.old.quotes.get(&index)
            && old.valid(d, item)
        {
            let mut patch = None;
            let checked = if let Some(Change::Text(token)) = &self.change {
                if let (Some(token), Some(slots)) = (token, &old.slots)
                    && let Some(i) = slots.text_leaf(&doc, token)
                {
                    patch = Some((
                        i,
                        Leaf::Text {
                            value: crate::effect::nominal::syntax::yumark::prose(token.text())
                                .into_owned(),
                            span: token.text_range().into(),
                        },
                    ));
                }
                Some((old.clone(), 0))
            } else if self.compatible {
                let direct = match &self.change {
                    Some(Change::Reference(id)) => old
                        .slots
                        .as_ref()
                        .and_then(|slots| slots.revise_one(&old.scheme, d, &doc, index, id)),
                    _ => None,
                };
                if let Some((scheme, count, i)) = direct {
                    if let Some(Change::Reference(id)) = &self.change
                        && let Some(node) = id.parent().and_then(|c| c.parent())
                    {
                        patch = Some((i, Leaf::Embedded(node)));
                    }
                    self.stats.indexed_quotes += 1;
                    Some((
                        Checked {
                            scheme,
                            ..old.clone()
                        },
                        count,
                    ))
                } else {
                    old.revise(d, item, &doc, index)
                }
            } else {
                None
            };
            if let Some((checked, changes)) = checked {
                if let (Some(cache), Some((i, leaf))) = (&mut d.render_code, patch) {
                    cache.edit(doc, i, leaf);
                }
                d.stored
                    .reuse_quote(item, checked.name.clone(), checked.scheme.clone());
                if let Some(slots) = &checked.slots {
                    self.stats.reused_requests += slots.len() - changes;
                }
                self.stats.changed_requests += changes;
                self.stats.reused_quotes += usize::from(changes == 0);
                self.next.quotes.insert(index, checked);
                return Ok(());
            }
        }
        let before = d.plan_count();
        d.check_root(item, Some(index))?;
        if before == d.plan_count()
            && let Some(checked) = Checked::read(d, item, &doc, index)
        {
            self.next.quotes.insert(index, checked);
        }
        Ok(())
    }
}
