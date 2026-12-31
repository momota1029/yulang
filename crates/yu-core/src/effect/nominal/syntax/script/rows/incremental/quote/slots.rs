//! Match the slot allocation in Source::quoted. Text contributes its
//! first request only. Each embedded scalar has a private key port and
//! contributes an independent row, even if two concrete keys coincide.
use super::super::super::super::super::yumark::{self, Leaf};
use super::*;

#[derive(Clone)]
pub(super) struct Slots {
    header: GreenNode,
    method: &'static str,
    paragraph: bool,
    text_at: Option<usize>,
    join: bool,
    // Physical piece number and logical leaf rank. Adjacent text tokens
    // share one leaf, but all embedded references have separate leaves.
    references: Arc<[(u32, u32)]>,
    leaves: usize,
}

fn scalar(d: &Driver<'_>, position: usize, site: &Node, name: &str) -> Option<Base> {
    if matches!(name, "true" | "false" | "ref") {
        return None;
    }
    let (Data::Scalar(base, Expr::Literal(_)), Some(key)) =
        d.global_entry(Some(position), name, site).ok()??
    else {
        return None;
    };
    // Resolve uses the stored interface before the runtime value.
    // A converted, weak, or polymorphic input needs the normal graph.
    if let Some(s) = d.stored.values.get(key)
        && (!matches!(&s.ty, Ty::Output(ids, b) if ids.is_empty() && *b == Bound::scalar(*base))
            || !s.elements.is_empty()
            || s.captures.is_some()
            || s.stored.is_some()
            || !s.orders.is_empty()
            || !s.arithmetic.is_empty()
            || !s.displays.is_empty())
    {
        return None;
    }
    Some(*base)
}

impl Slots {
    pub(super) fn read(
        d: &Driver<'_>,
        item: &Node,
        doc: &Node,
        position: usize,
    ) -> Option<(Self, Vec<Base>)> {
        let head = item.first_child()?;
        let binder = one(&one(&head, K::Pattern).ok()?, K::IdentifierPattern).ok()?;
        plain_identifier(&binder)?;
        let mut references = Vec::new();
        let plan = yumark::indexed_run(doc, |index| references.push((index, 0))).ok()?;
        let (renderer, contract) = d.attached.renderer(plan.method, item)?;
        if renderer.unary.is_some() || contract.wrapper.is_some() {
            return None;
        }
        let join = plan.leaves.len() > 1;
        let mut keys = Vec::with_capacity(plan.leaves.len());
        let mut text_at = None;
        let mut known = HashMap::new();
        let mut rank = 0;
        for (i, leaf) in plan.leaves.iter().enumerate() {
            let base = match leaf {
                Leaf::Text { .. } if text_at.is_some() => continue,
                Leaf::Text { .. } => {
                    text_at = Some(keys.len());
                    Base::Str
                }
                Leaf::Embedded(n) => {
                    references[rank].1 = i as u32;
                    rank += 1;
                    let id = one(&one(n, K::OperatorChain).ok()?, K::IdentifierExpression).ok()?;
                    let name = plain_identifier(&id)?;
                    if let Some(b) = known.get(name) {
                        *b
                    } else {
                        let b = scalar(d, position, &id, name)?;
                        known.insert(name.to_owned(), b);
                        b
                    }
                }
            };
            keys.push(base);
        }
        Some((
            Self {
                header: head.green().into_owned(),
                method: plan.method,
                paragraph: plan.paragraph,
                text_at,
                join,
                references: references.into(),
                leaves: plan.leaves.len(),
            },
            keys,
        ))
    }

    // Establish the correspondence once from an ordinary successful
    // solve. The declaration environment and this shape must both agree
    // before a later edit can substitute new scalar keys.
    pub(super) fn matches(&self, d: &Driver<'_>, s: &Scheme, item: &Node, keys: &[Base]) -> bool {
        let Ty::Arrow(arg, _, out) = &s.ty else {
            return false;
        };
        let Ty::Input(format, None) = **arg else {
            return false;
        };
        if !matches!(**out, Ty::Output(..))
            || s.elements.len() != self.len() + usize::from(self.join) + usize::from(self.paragraph)
        {
            return false;
        }
        let Some((role, _)) = d.attached.renderer(self.method, item) else {
            return false;
        };
        let mut demands = s.elements.iter();
        for &base in keys {
            let Some(e) = demands.next() else {
                return false;
            };
            let Some(k) = &e.key else { return false };
            if e.inputs.as_slice() != [format]
                || e.lower != Bound::NEVER
                || e.receiver.is_some()
                || k.explicit
                || !k.vars.is_empty()
                || k.lower != Bound::scalar(base)
                || !k.declaration.as_ref().is_some_and(|r| Arc::ptr_eq(role, r))
            {
                return false;
            }
        }
        true
    }

    pub(super) fn changes(&self, new: &Self, previous: &Scheme, keys: &[Base]) -> Option<usize> {
        if self.header != new.header
            || self.method != new.method
            || self.paragraph != new.paragraph
            || self.text_at != new.text_at
            || self.join != new.join
            || self.len() != keys.len()
        {
            return None;
        }
        let mut n = 0;
        for (e, &base) in previous.elements.iter().zip(keys) {
            n += usize::from(e.key.as_ref()?.lower != Bound::scalar(base));
        }
        Some(n)
    }

    // Quoted.slot_demand. Count preceding embeddings and at most one
    // preceding text request. Paragraph whitespace may have no request.
    pub(super) fn revise_one(
        &self,
        previous: &Arc<Scheme>,
        d: &Driver<'_>,
        doc: &Node,
        position: usize,
        id: &Node,
    ) -> Option<(Arc<Scheme>, usize, usize)> {
        let piece = yumark::piece_index(doc, id)?;
        let rank = self.references.binary_search_by_key(&piece, |r| r.0).ok()?;
        let slot = rank + usize::from(self.text_at.is_some_and(|at| at <= rank));
        let base = scalar(d, position, id, plain_identifier(id)?)?;
        let (scheme, changes) = Requirements::rekey_at(previous, slot, base)?;
        Some((scheme, changes, self.references[rank].1 as usize))
    }

    pub(super) fn text_leaf(&self, doc: &Node, t: &yu_syntax::SyntaxToken) -> Option<usize> {
        // A single changed token must own the whole text leaf. Multi-line
        // runs use normal segmentation, including paragraph trimming.
        if [t.prev_token(), t.next_token()]
            .into_iter()
            .flatten()
            .any(|n| {
                matches!(
                    n.kind(),
                    K::Newline | K::YmText | K::LineComment | K::BlockComment | K::MathEscape
                )
            })
        {
            return None;
        }
        let piece = yumark::ordinal(doc, t.parent()?, t.index())?;
        let next = self.references.partition_point(|r| r.0 < piece);
        self.references
            .get(next)
            .map_or(self.leaves, |r| r.1 as usize)
            .checked_sub(1)
    }

    pub(super) fn len(&self) -> usize {
        self.references.len() + usize::from(self.text_at.is_some())
    }
}
