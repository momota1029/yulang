//! Project quotes into ordinary lambdas without changing byte positions.
//! The apostrophe cannot be spelled as a source identifier. Nested quotes
//! introduce independent bindings, just as nested lambdas do.
use super::super::K;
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
