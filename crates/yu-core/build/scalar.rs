// Matched in the same standard syntax tree that is packed for the compiler.
use yu_syntax::{SyntaxKind as K, SyntaxNode as Node};

pub(super) type Operand<'a> = (&'a str, (u32, u32));

// A saturated primitive must consume each formal exactly once, in order.
pub(super) fn primitive<'a>(
    expression: &Node,
    method: &str,
    args: &[&'a str],
) -> Option<Vec<Operand<'a>>> {
    let call = words(expression);
    let [builtin, path, name, supplied @ ..] = call.as_slice() else {
        return None;
    };
    if builtin != "builtin" || path != "::" || name != method || supplied != args {
        return None;
    }
    let mut chain = expression.children();
    if chain.next()?.kind() != K::IdentifierExpression || chain.next()?.kind() != K::PathTail {
        return None;
    }
    let mut operands = Vec::with_capacity(args.len());
    for &arg in args {
        let actual = chain.next()?;
        if actual.kind() != K::MlArgument || matches!(arg, "true" | "false" | "_" | "builtin") {
            return None;
        }
        let [value] = parts(&actual, [K::OperatorChain])?;
        let [id] = parts(&value, [K::IdentifierExpression])?;
        if value.text_range() != id.text_range() || id.text() != arg {
            return None;
        }
        operands.push((arg, range(&id)));
    }
    chain.next().is_none().then_some(operands)
}

pub(super) fn parts<const N: usize>(node: &Node, kinds: [K; N]) -> Option<[Node; N]> {
    let items: Vec<_> = node.children().collect();
    if !items.iter().map(Node::kind).eq(kinds) {
        return None;
    }
    items.try_into().ok()
}

pub(super) fn words(node: &Node) -> Vec<String> {
    node.descendants_with_tokens()
        .filter_map(|t| t.into_token())
        .filter(|t| {
            !matches!(
                t.kind(),
                K::Whitespace | K::LineComment | K::BlockComment | K::Newline
            )
        })
        .map(|t| t.text().to_owned())
        .collect()
}

pub(super) fn range(node: &Node) -> (u32, u32) {
    (
        node.text_range().start().into(),
        node.text_range().len().into(),
    )
}
