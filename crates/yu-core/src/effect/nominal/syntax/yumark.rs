//! Parse checked quotes into suspended leaves and fold each inline run in source order.
pub(super) mod math;
mod prose;
pub(crate) use prose::prose;
mod quote;
pub(super) use quote::{Plan, RunPlan, Step, indexed_run, plan};
mod surface;
pub(super) use surface::{
    FORMAT, block_call, code_fence, command_site, definition, embed, emphasis, heading,
    inline_code, inline_link, list_item, ordinal, piece_index, suspend,
};
#[cfg(test)]
mod tests;
pub use quote::{Document, Leaf, Paragraph, quotation};

// These nodes can occur in a statement stream only as projected
// manuscript declarations. Ordinary expressions have an OperatorChain.
pub(super) fn anchor_name(item: &super::Node) -> Option<String> {
    matches!(
        item.kind(),
        super::K::IdentifierExpression | super::K::StringLiteral
    )
    .then(|| item.first_token().unwrap().text().to_owned())
}

pub(super) const REGISTER: &str = "'register";

/// Recover the original spans for a standalone, single-quotation manuscript.
/// Multiple block quotations require an explicit choice by the renderer.
pub fn single_block(
    source: std::sync::Arc<str>,
) -> Result<Option<Vec<Paragraph>>, super::Diagnostic> {
    let root = super::Prelude::standard()?.parse(source)?;
    let mut blocks = root.descendants().filter(|n| {
        matches!(
            n.kind(),
            super::K::BlockDocumentExpression | super::K::Manuscript
        )
    });
    let Some(node) = blocks.next() else {
        return Ok(None);
    };
    if blocks.next().is_some() {
        return Ok(None);
    }
    match quotation(&node)? {
        Document::Block(paragraphs) => Ok(Some(paragraphs)),
        Document::Inline(_) => unreachable!(),
    }
}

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
