//! §3c.6. Lower &label::run init action to a local cell and a direct
//! call. An extra function taking the action as a parameter would protect
//! its row (§5.4) from the very handler that owns the fresh reference.
use super::super::{spellings, tokens};
use super::{Element, Frame, GreenNode, GreenNodeData, GreenToken, K, Node};

pub(super) fn candidate(frame: &Frame<'_>, path: &GreenNodeData) -> bool {
    if frame.node.kind() != K::OperatorChain.into() || !run(path) {
        return false;
    }
    let consumed = frame.node.children().len() - frame.rest.len();
    consumed.checked_sub(2)
        .and_then(|index| frame.node.children().nth(index)?.into_node())
        .is_some_and(|n| n.kind() == K::IdentifierExpression.into()
             && matches!(spellings(n).next(), Some((K::SigilIdentifier, s)) if s.starts_with('&')))
}

fn run(path: &GreenNodeData) -> bool {
    spellings(path).eq([(K::ColonColon, "::"), (K::Identifier, "run")])
}

pub(super) fn project(chain: GreenNode, source: &str) -> GreenNode {
    let root = Node::new_root(chain);
    let mut parts = root.children_with_tokens().peekable();
    let mut output = Vec::new();
    while let Some(part) = parts.next() {
        if let Some(head) = part.as_node()
            && let Some((block, end)) = handler(head, source)
        {
            output.push(block);
            while parts.next_if(|p| p.index() <= end).is_some() {}
        } else {
            output.push(match part {
                rowan::NodeOrToken::Node(n) => n.green().into_owned().into(),
                rowan::NodeOrToken::Token(t) => t.green().to_owned().into(),
            });
        }
    }
    let result = GreenNode::new(K::OperatorChain.into(), output);
    debug_assert_eq!(result.text_len(), root.text_range().len());
    result
}

// The cell and its use have a private key. The source name is the
// effect label only. In particular a free $a in the callback still
// denotes the outer $a when the new handler is written &a::run.
pub(in super::super) fn label(head: &Node, name: &str) -> String {
    if name.is_empty()
        && let Some(header) = head.parent().and_then(|p| p.parent())
        && let Some(intro) = tokens(&header).next()
        && intro.kind() == K::MyKw
        && intro.text().starts_with('&')
    {
        return intro.text().to_owned();
    }
    format!("&{name}")
}

// A zero-width SigilIdentifier can only be the implicit argument below.
pub(in super::super) fn sigil(text: &str) -> &str {
    if text.is_empty() { "&" } else { text }
}

fn handler(head: &Node, source: &str) -> Option<(Element, usize)> {
    if head.kind() != K::IdentifierExpression {
        return None;
    }
    let name = tokens(head).next()?;
    if name.kind() != K::SigilIdentifier || !name.text().starts_with('&') {
        return None;
    }
    let path = head.next_sibling()?;
    if path.kind() != K::PathTail || !run(&path.green()) {
        return None;
    }
    let mut tail = path.next_sibling()?;
    let mut args = smallvec::SmallVec::<[Node; 2]>::new();
    loop {
        if !matches!(
            tail.kind(),
            K::MlArgument | K::ColonApplicationTail | K::CallTail
        ) {
            return None;
        }
        let before = args.len();
        for n in tail.children() {
            if !matches!(
                n.kind(),
                K::OperatorChain | K::IndentedStatementBlock | K::BracedStatementBlockExpression
            ) {
                return None;
            }
            args.push(n);
            if args.len() > 2 {
                return None;
            }
        }
        if args.len() == before {
            if tail.kind() != K::CallTail {
                return None;
            }
            // §3.2: f() supplies one unit. Keep its source range until
            // the header and separator have been laid out.
            args.push(tail.clone());
        }
        if args.len() == 2 {
            break;
        }
        tail = tail.next_sibling()?;
    }
    let [init, action] = args.as_slice() else {
        return None;
    };
    let start = |n: &Node| usize::from(n.text_range().start());
    let end = |n: &Node| usize::from(n.text_range().end());
    let offset = usize::from(name.text_range().start());
    let prefix = &source[start(head)..offset];
    // The anonymous cell occupies one byte of the original separator.
    // Retain the remaining punctuation as trivia, so a comma between
    // arguments cannot turn the enclosing block into a record.
    let gap = source.get(offset + name.text().len() + 1..start(init))?;
    let pattern = node(K::IdentifierPattern, [tok(K::SigilIdentifier, "$")]);
    let header = node(
        K::BindingHeader,
        [
            tok(K::BlockComment, prefix),
            tok(K::MyKw, name.text()),
            node(K::Pattern, [pattern]),
            tok(K::Equals, ""),
            tok(K::BlockComment, gap),
        ],
    );
    let expression = |n: &Node| {
        if n.kind() == K::CallTail {
            let unit = GreenNode::new(
                K::ParenthesizedExpression.into(),
                n.green().children().map(|part| part.to_owned()),
            );
            node(K::OperatorChain, [unit.into()])
        } else if n.kind() == K::OperatorChain {
            n.green().into_owned().into()
        } else {
            node(K::OperatorChain, [n.green().into_owned().into()])
        }
    };
    let body = node(K::BindingBody, [expression(init)]);
    let binding = node(K::BindingStatement, [header, body]);
    let separator = node(
        K::BlockStatementSeparator,
        [
            tok(K::Semicolon, ""),
            tok(K::BlockComment, &source[end(init)..start(action)]),
        ],
    );
    let callback = expression(action);
    let callee = node(
        K::ParenthesizedExpression,
        [tok(K::LParen, ""), callback, tok(K::RParen, "")],
    );
    let reference = node(K::IdentifierExpression, [tok(K::SigilIdentifier, "")]);
    let arg = node(K::MlArgument, [node(K::OperatorChain, [reference])]);
    let call = node(K::OperatorChain, [callee, arg]);
    let block = node(
        K::BracedStatementBlockExpression,
        [
            tok(K::LBrace, ""),
            node(K::Statement, [binding]),
            separator,
            node(K::Statement, [call]),
            tok(K::BlockComment, &source[end(action)..end(&tail)]),
            tok(K::RBrace, ""),
        ],
    );
    Some((block, tail.index()))
}

fn tok(kind: K, text: &str) -> Element {
    GreenToken::new(kind.into(), text).into()
}

fn node<const N: usize>(kind: K, parts: [Element; N]) -> Element {
    GreenNode::new(kind.into(), parts).into()
}
