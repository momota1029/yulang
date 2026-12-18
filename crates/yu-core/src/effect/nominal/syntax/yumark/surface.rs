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
        // A trailing block starts directly with the opening brace.
        if child.kind() == K::Apostrophe.into()
            || child.kind() == K::LBrace.into()
            || child.kind() == K::LBracket.into()
            || child.kind() == K::Colon.into()
        {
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
    let mut parts = Vec::new();
    let mut args = None;
    for child in n.children() {
        match child {
            // A chapter carries a module route instead of a value argument.
            NodeOrToken::Node(tree) if tree.kind() == K::UseTree.into() => return n,
            NodeOrToken::Token(t) if t.kind() == K::Identifier.into() => {
                parts.push(
                    GreenNode::new(K::IdentifierExpression.into(), [child.to_owned()]).into(),
                );
            }
            NodeOrToken::Token(t) if t.kind() == K::YmText.into() => {
                parts.push(text(t.text()));
            }
            NodeOrToken::Node(list) if list.kind() == K::YmYulangArgs.into() => {
                args = Some(list.children().map(|c| c.to_owned()).collect::<Vec<_>>());
            }
            NodeOrToken::Node(body) if body.kind() == K::LambdaExpression.into() => {
                args.get_or_insert_with(Vec::new)
                    .push(GreenNode::new(K::OperatorChain.into(), [child.to_owned()]).into());
            }
            _ => {
                if let Some(items) = args.take() {
                    parts.push(GreenNode::new(K::CallTail.into(), items).into());
                }
                parts.push(child.to_owned());
            }
        }
    }
    if let Some(items) = args {
        parts.push(GreenNode::new(K::CallTail.into(), items).into());
    }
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

// A document binding has its own statement parent. This keeps adjacent
// definitions out of each other's recursive group. Preserve every source
// byte, including the slash and the optional terminator.
pub(in super::super) fn definition(n: GreenNode) -> GreenNode {
    let mut header = Vec::new();
    let mut body = Vec::new();
    for child in n.children() {
        match child {
            NodeOrToken::Node(h) if h.kind() == K::YmMyBindingHead.into() => {
                header.extend(h.children().map(|it| it.to_owned()));
            }
            NodeOrToken::Node(b) if b.kind() == K::YmMyExpressionBody.into() => {
                let mut it = b.children();
                header.extend(it.next().map(|c| c.to_owned()));
                body.extend(it.map(|c| c.to_owned()));
            }
            _ => header.push(child.to_owned()),
        }
    }
    let binding = GreenNode::new(
        K::BindingStatement.into(),
        [
            GreenNode::new(K::BindingHeader.into(), header).into(),
            GreenNode::new(K::BindingBody.into(), body).into(),
        ],
    );
    let stmt = GreenNode::new(K::Statement.into(), [binding.into()]);
    GreenNode::new(K::YmMy.into(), [stmt.into()])
}

// A projected head occupies no bytes. Its marker identifies the implicit
// heading command or the postfix name kept at its original source offset.
// All arguments are ordinary ML applications, including nested quotes.
fn command(marker: K, args: Vec<NodeOrToken<GreenNode, GreenToken>>) -> GreenNode {
    let head = GreenNode::new(
        K::IdentifierExpression.into(),
        [GreenToken::new(marker.into(), "").into()],
    );
    let mut parts = vec![head.into()];
    parts.extend(args);
    let chain = GreenNode::new(K::OperatorChain.into(), parts);
    GreenNode::new(K::YmInlineRef.into(), [chain.into()])
}

fn arg(value: GreenNode) -> NodeOrToken<GreenNode, GreenToken> {
    let chain = GreenNode::new(K::OperatorChain.into(), [value.into()]);
    GreenNode::new(K::MlArgument.into(), [chain.into()]).into()
}

fn text(value: &str) -> NodeOrToken<GreenNode, GreenToken> {
    arg(GreenNode::new(
        K::StringLiteral.into(),
        [GreenToken::new(K::StringText.into(), value).into()],
    ))
}

pub(in super::super) fn heading(n: GreenNode) -> GreenNode {
    let mut parts = Vec::new();
    let mut named = false;
    let mut titled = false;
    for c in n.children() {
        if c.kind() == K::YmHeadingMarker.into() {
            parts.push(arg(GreenNode::new(
                K::IntegerLiteral.into(),
                [c.to_owned()],
            )));
        } else if let NodeOrToken::Token(t) = c
            && t.kind() == K::Identifier.into()
        {
            named = true;
            parts.push(text(t.text()));
        } else if let NodeOrToken::Token(t) = c
            && t.kind() == K::YmText.into()
        {
            if !named {
                parts.push(text(""));
            }
            parts.push(text(t.text()));
            titled = true;
        } else {
            parts.push(c.to_owned());
        }
    }
    if !titled {
        if !named {
            parts.push(text(""));
        }
        parts.push(text(""));
    }
    command(K::YmHeadingMarker, parts)
}

pub(in super::super) fn postfix(n: GreenNode) -> GreenNode {
    let Some(NodeOrToken::Node(body)) = n.children().last() else {
        return n;
    };
    if body.kind() != K::LambdaExpression.into() && body.kind() != K::YmInlineApplyArgs.into() {
        return n;
    }
    let mut children = n.children().peekable();
    let mut left = Vec::new();
    while let Some(c) = children.next_if(|c| c.kind() != K::Colon.into()) {
        left.push(c.to_owned());
    }
    let mut parts = vec![arg(suspend(GreenNode::new(
        K::InlineDocumentExpression.into(),
        left,
    )))];
    for c in children {
        if let NodeOrToken::Node(head) = c
            && head.kind() == K::YmInlineApplyHead.into()
        {
            parts.extend(head.children().map(|x| x.to_owned()));
        } else if let NodeOrToken::Node(doc) = c
            && doc.kind() == K::LambdaExpression.into()
        {
            parts.push(arg(doc.to_owned()));
        } else if let NodeOrToken::Node(args) = c
            && args.kind() == K::YmInlineApplyArgs.into()
        {
            parts.push(
                GreenNode::new(K::CallTail.into(), args.children().map(|x| x.to_owned())).into(),
            );
        } else {
            parts.push(c.to_owned());
        }
    }
    command(K::Colon, parts)
}

// The call has an empty head in the projection so its operands retain
// their exact byte ranges. Report the source spelling on lookup errors.
pub(in super::super) fn command_site(head: &Node) -> Option<rowan::TextRange> {
    if head.kind() != K::IdentifierExpression || !head.text_range().is_empty() {
        return None;
    }
    let chain = head.parent()?;
    match head.first_token()?.kind() {
        K::Colon => super::super::tokens(&chain)
            .find(|t| t.kind() == K::Identifier)
            .map(|t| t.text_range()),
        K::YmHeadingMarker => chain
            .descendants()
            .find(|n| n.kind() == K::IntegerLiteral)
            .map(|n| n.text_range()),
        _ => None,
    }
}
