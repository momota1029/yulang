//! A non-owning location, resolved only against its original document.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SyntaxNodePtr<L: Language> {
    range: TextRange,
    kind: L::Kind,
}
impl<L: Language> SyntaxNodePtr<L> {
    pub fn new(node: &SyntaxNode<L>) -> Self {
        Self {
            range: node.text_range(),
            kind: node.kind(),
        }
    }
    pub fn try_to_node(&self, root: &SyntaxNode<L>) -> Option<SyntaxNode<L>> {
        if root.parent().is_some() || !root.text_range().contains_range(self.range) {
            return None;
        }
        let mut node = root.clone();
        loop {
            if node.text_range() == self.range && node.kind() == self.kind {
                return Some(node);
            }
            node = node.child_or_token_at_range(self.range)?.into_node()?;
        }
    }
}
