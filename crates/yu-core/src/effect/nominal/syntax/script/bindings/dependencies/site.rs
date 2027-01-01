//! A read identifies one occurrence. For an ordinary immutable word
//! one byte selects the exact token within the original scan root.
//! A default may lie outside the definition body, so keep its own root.
use super::{Node, SyntaxToken, path_tail};
use rowan::{GreenToken, TextRange, TextSize};

#[derive(Clone, Debug)]
pub(in super::super::super) enum Reference {
    Word {
        root: Node,
        token: GreenToken,
        start: TextSize,
        #[cfg(any(test, not(target_family = "wasm")))]
        head: TextSize,
    },
    Exact(SyntaxToken),
}

impl Reference {
    pub fn text(&self) -> &str {
        match self {
            Self::Word { token, .. } => token.text(),
            Self::Exact(t) => t.text(),
        }
    }

    pub fn text_range(&self) -> TextRange {
        match self {
            Self::Word { start, token, .. } => TextRange::at(*start, token.text_len()),
            Self::Exact(t) => t.text_range(),
        }
    }

    // Expression keys include any leading trivia on the head node.
    #[cfg(any(test, not(target_family = "wasm")))]
    pub fn head_position(&self) -> Option<u32> {
        match self {
            Self::Word { head, .. } => Some((*head).into()),
            Self::Exact(t) => Some(t.parent()?.text_range().start().into()),
        }
    }

    pub fn is_local_name(&self) -> bool {
        match self {
            Self::Word { .. } => true,
            Self::Exact(t) => t.parent().and_then(|n| path_tail(&n)).is_none(),
        }
    }

    pub fn token(&self) -> SyntaxToken {
        match self {
            Self::Word { root, start, .. } => root
                .covering_element(TextRange::at(*start, 1.into()))
                .into_token()
                .expect("nonempty word on an immutable syntax path"),
            Self::Exact(t) => t.clone(),
        }
    }

    // Rowan token equality uses the green pointer and absolute offset.
    // Comparing spelling alone would include shadowed self-calls.
    pub fn matches(&self, other: &SyntaxToken) -> bool {
        match self {
            Self::Word { start, token, .. } => {
                *start == other.text_range().start() && std::ptr::eq(&**token, other.green())
            }
            Self::Exact(t) => t == other,
        }
    }

    // Only for scheduling lookups that discard diagnostics. With an
    // item position, Link resolves by that position and name. Bundled
    // members still require the original source root. Linked headers
    // without a position can depend on the full ancestry and offset.
    pub fn lookup_anchor(&self, position: Option<usize>, linked: bool) -> Option<&Node> {
        match self {
            Self::Word { root, .. } if position.is_some() || !linked => Some(root),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{K, Reads, tokens};
    use super::*;

    fn words(prefix: &str) -> Node {
        let mut b = rowan::GreenNodeBuilder::new();
        b.start_node(K::BindingBody.into());
        b.token(K::Whitespace.into(), prefix);
        b.start_node(K::OperatorChain.into());
        for spelling in ["名", "", "名", "別"] {
            b.start_node(K::IdentifierExpression.into());
            if !spelling.is_empty() {
                b.token(K::Whitespace.into(), " ");
            }
            b.token(K::Identifier.into(), spelling);
            b.finish_node();
        }
        b.finish_node();
        b.finish_node();
        Node::new_root(b.finish()).first_child().unwrap()
    }

    #[test]
    fn byte_sites_keep_the_exact_head_token_and_source() {
        let a = words("  ");
        let b = words("\n\n");
        for root in [a.clone(), b, a.clone_for_update()] {
            let mut reads = Reads::default();
            reads.scan(None, &root, "名", &|_| false);
            assert!(reads.recursive);
            assert_eq!(reads.references.len(), 4);
            let mut deferred = 0;
            for (r, head) in reads.references.iter().zip(root.children()) {
                let t = tokens(&head).next().unwrap();
                assert_eq!(r.token(), t);
                assert_eq!(r.token().parent().unwrap(), head);
                assert_eq!(r.token().parent_ancestors().last(), root.ancestors().last());
                assert_eq!(r.text_range(), t.text_range());
                assert_eq!(r.head_position(), Some(head.text_range().start().into()));
                assert!(r.matches(&t));
                assert!(r.lookup_anchor(None, true).is_none());
                if r.lookup_anchor(Some(0), true).is_some() {
                    assert!(!r.text().is_empty());
                    deferred += 1;
                }
            }
            assert!(!reads.references[0].matches(&reads.references[2].token()));
            assert_eq!(
                deferred,
                if matches!(root.green(), std::borrow::Cow::Borrowed(_)) {
                    3
                } else {
                    0
                }
            );
        }
    }
}
