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
    lambda.push(GreenNode::new(n.kind(), children.map(|x| x.to_owned())).into());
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
