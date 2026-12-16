//! Project quotes into ordinary lambdas without changing byte positions.
//! The apostrophe cannot be spelled as a source identifier. Nested quotes
//! introduce independent bindings, just as nested lambdas do.
use super::super::{K, Node};
use rowan::{GreenNode, GreenToken, NodeOrToken};

pub(in super::super) const FORMAT: &str = "'";

pub(in super::super) fn suspend(n: GreenNode) -> GreenNode {
    let mut children = n.children();
    let mut lambda = Vec::new();
    for child in children.by_ref() {
        if child.kind() == K::Apostrophe.into() {
            lambda.push(GreenToken::new(K::Identifier.into(), FORMAT).into());
            break;
        }
        lambda.push(child.to_owned());
    }
    lambda.push(
        GreenNode::new(
            n.kind(),
            children.map(|x| match x {
                NodeOrToken::Node(doc)
                    if doc.kind() == K::YmDoc.into() && doc.children().len() > FANOUT =>
                {
                    pack(doc).into()
                }
                _ => x.to_owned(),
            }),
        )
        .into(),
    );
    GreenNode::new(K::LambdaExpression.into(), lambda)
}

// Keep the wrapper as the source site for the drawing requirement. The
// contents take the usual name resolution and call path, including SCCs.
pub(in super::super) fn embed(n: GreenNode) -> GreenNode {
    let parts = n.children().map(|child| match child {
        NodeOrToken::Token(t) if t.kind() == K::Identifier.into() => {
            GreenNode::new(K::IdentifierExpression.into(), [child.to_owned()]).into()
        }
        NodeOrToken::Node(args) if args.kind() == K::YmYulangArgs.into() => {
            GreenNode::new(K::CallTail.into(), args.children().map(|c| c.to_owned())).into()
        }
        _ => child.to_owned(),
    });
    let chain = GreenNode::new(K::OperatorChain.into(), parts);
    GreenNode::new(n.kind(), [chain.into()])
}

// This is the private, post-parse projection. The parser and recovery
// still see a flat document. A replacement copies at most 32 children
// per document level. JoinInline never sees these storage boundaries.
const FANOUT: usize = 32;

fn pack(doc: &rowan::GreenNodeData) -> GreenNode {
    let mut layer = doc.children().map(|e| e.to_owned()).collect::<Vec<_>>();
    while layer.len() > FANOUT {
        let mut next = Vec::with_capacity(layer.len().div_ceil(FANOUT));
        let mut items = layer.into_iter();
        while items.len() > 0 {
            let group = GreenNode::new(doc.kind(), items.by_ref().take(FANOUT));
            next.push(NodeOrToken::Node(group));
        }
        layer = next;
    }
    GreenNode::new(doc.kind(), layer)
}

// pack fills every group except the rightmost group at each level.
// Hence the path from the outer YmDoc spells the ordinal in base FANOUT.
// Never use shifted byte offsets as an index into a previous revision.
pub(in super::super) fn piece_index(doc: &Node, id: &Node) -> Option<u32> {
    let reference = id.parent()?.parent()?;
    if reference.kind() != K::YmInlineRef {
        return None;
    }
    ordinal(doc, reference.parent()?, reference.index())
}

pub(in super::super) fn ordinal(doc: &Node, mut group: Node, child: usize) -> Option<u32> {
    let mut index = child as u64;
    let mut stride = FANOUT as u64;
    if group.kind() != K::YmDoc {
        return None;
    }
    while let Some(parent) = group.parent() {
        if parent.kind() != K::YmDoc {
            if parent != *doc {
                return None;
            }
            return u32::try_from(index).ok();
        }
        index += group.index() as u64 * stride;
        stride *= FANOUT as u64;
        group = parent;
    }
    None
}
