//! §1.5. Infix and nullfix declarations supply a binding in their own
//! module. Fold the operator header and its following RHS together for
//! semantic consumers only. Keep every source byte and the original CST.
use super::*;
use crate::effect::nominal::syntax::{tokens, unsupported};
use yu_syntax::{HeaderInfo, OperatorFixity};

fn green(part: NodeOrToken<Node, yu_syntax::SyntaxToken>) -> NodeOrToken<GreenNode, GreenToken> {
    match part {
        NodeOrToken::Node(n) => n.green().into_owned().into(),
        NodeOrToken::Token(t) => t.green().to_owned().into(),
    }
}

pub(in super::super) fn operator_bindings(
    root: &Node,
    header: &HeaderInfo,
) -> Result<Node, Diagnostic> {
    let mut parts = root.children_with_tokens();
    let mut items = Vec::new();
    let mut declarations = header.operators().iter();
    while let Some(part) = parts.next() {
        if part.kind() != K::OperatorHeader {
            items.push(green(part));
            continue;
        }
        let head = part.into_node().unwrap();
        let op = declarations
            .next()
            .filter(|op| {
                matches!(op.fixity(), OperatorFixity::Infix | OperatorFixity::Nullfix)
                    && op.range().start == usize::from(head.text_range().start())
            })
            .ok_or_else(|| unsupported(&head))?;
        let name = head
            .children()
            .find(|n| n.kind() == K::OperatorName)
            .ok_or_else(|| unsupported(&head))?;
        let token = tokens(&name)
            .find(|t| t.kind() == K::Operator && t.text() == op.name())
            .ok_or_else(|| unsupported(&head))?;
        let mut binding = Vec::new();
        for t in head
            .descendants_with_tokens()
            .filter_map(NodeOrToken::into_token)
        {
            if t == token {
                let id = GreenToken::new(K::Identifier.into(), t.text());
                let pattern = GreenNode::new(K::IdentifierPattern.into(), [id.into()]);
                binding.push(GreenNode::new(K::Pattern.into(), [pattern.into()]).into());
            } else {
                binding.push(t.green().to_owned().into());
            }
        }
        let mut body = Vec::new();
        loop {
            let next = parts.next().ok_or_else(|| unsupported(&head))?;
            let done = next.as_node().is_some();
            body.push(green(next));
            if done {
                break;
            }
        }
        let binding = GreenNode::new(K::BindingHeader.into(), binding);
        let body = GreenNode::new(K::BindingBody.into(), body);
        items
            .push(GreenNode::new(K::BindingStatement.into(), [binding.into(), body.into()]).into());
    }
    Ok(Node::new_root(GreenNode::new(root.kind().into(), items)))
}
