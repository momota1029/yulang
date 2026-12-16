//! Structural pass for an already segmented, inline-only sequence.
//! Mirrors InlineTree.balance and InlineTree.fold. A source element can
//! retain its span and a suspended expression throughout lowering.

/// The join sees the two child results in source order.
pub enum InlineStep<'a, T, V> {
    Leaf(&'a T),
    Join(V, V),
}

/// Visit exactly one leaf per element, then one join per internal node.
/// Empty input has no root. The caller decides what an empty document means.
/// Splitting slices avoids copying subtrees and keeps stack depth logarithmic.
pub fn fold_inline<'a, T, V, E>(
    items: &'a [T],
    mut visit: impl FnMut(InlineStep<'a, T, V>) -> Result<V, E>,
) -> Result<Option<V>, E> {
    fn build<'a, T, V, E>(
        items: &'a [T],
        visit: &mut impl FnMut(InlineStep<'a, T, V>) -> Result<V, E>,
    ) -> Result<V, E> {
        if let [item] = items {
            return visit(InlineStep::Leaf(item));
        }
        let (left, right) = items.split_at(items.len() / 2);
        let l = build(left, visit)?;
        let r = build(right, visit)?;
        visit(InlineStep::Join(l, r))
    }

    if items.is_empty() {
        return Ok(None);
    }
    build(items, &mut visit).map(Some)
}
