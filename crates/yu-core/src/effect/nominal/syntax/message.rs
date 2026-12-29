//! Parse the shared non-returning primitive once. Resolve every
//! interpolation at its site and leave formatting to the selected arm.
use std::sync::Arc;
use yu_syntax::{SyntaxKind as K, SyntaxNode as Node};

#[path = "message/heredoc.rs"]
pub(super) mod heredoc;

#[derive(Clone)]
pub(super) enum Part<T> {
    Text(Arc<str>),
    Value(T),
}

/// Static abort templates carry plain fields only. Reject unsupported
/// markers before converting to a template.
pub(super) fn parse<T>(
    rhs: &Node,
    resolve: impl FnMut(Node) -> Result<T, Node>,
) -> Result<Vec<Part<T>>, Node> {
    let literal = only(&abort_arg(rhs)?, K::StringLiteral)?;
    parts(&literal, resolve)
}

pub(super) fn abort_arg(rhs: &Node) -> Result<Node, Node> {
    let mut expr = rhs.children();
    let (Some(module), Some(op), Some(arg), None) =
        (expr.next(), expr.next(), expr.next(), expr.next())
    else {
        return Err(rhs.clone());
    };
    if module.kind() != K::IdentifierExpression
        || op.kind() != K::PathTail
        || arg.kind() != K::MlArgument
        || !named(&module, "builtin")
        || !named(&op, "abort")
    {
        return Err(rhs.clone());
    }
    only(&arg, K::OperatorChain)
}

pub(super) fn parts<T>(
    literal: &Node,
    mut resolve: impl FnMut(Node) -> Result<T, Node>,
) -> Result<Vec<Part<T>>, Node> {
    with_escapes(
        literal,
        |x, spec| if spec.is_none() { resolve(x) } else { Err(x) },
        |_| None,
    )
}

pub(super) fn with_escapes<T>(
    literal: &Node,
    mut resolve: impl FnMut(Node, Option<String>) -> Result<T, Node>,
    escape: impl Fn(&Node) -> Option<char>,
) -> Result<Vec<Part<T>>, Node> {
    let mut parts = Vec::new();
    let mut quoted = false;
    let mut layout = None;
    for part in literal.children_with_tokens() {
        match part.kind() {
            K::StringStart => {
                quoted = true;
                if part.text_range().len() >= 3.into() {
                    layout = Some(heredoc::Layout::measure(literal).map_err(|_| literal.clone())?);
                }
            }
            K::StringEnd => quoted = false,
            K::Whitespace | K::Newline | K::LineComment | K::BlockComment if !quoted => {}
            K::StringEscape => {
                let node = part.into_node().ok_or_else(|| literal.clone())?;
                let decoded = escape(&node).ok_or_else(|| literal.clone())?;
                let mut bytes = [0; 4];
                parts.push(Part::Text(Arc::from(&*decoded.encode_utf8(&mut bytes))));
            }
            K::StringText => {
                let token = part.into_token().ok_or_else(|| literal.clone())?;
                let text = match &layout {
                    None => Arc::from(token.text()),
                    Some(layout) => {
                        let offset = token.text_range().start() - literal.text_range().start();
                        layout.text(offset.into(), token.text()).into()
                    }
                };
                parts.push(Part::Text(text));
            }
            K::StringInterpolation => {
                let expr = part.into_node().unwrap();
                let mut markers = expr
                    .children_with_tokens()
                    .filter(|t| t.kind() == K::StringInterpolationFormatText);
                let spec = match markers.next() {
                    Some(t) if markers.next().is_none() => Some(t.to_string()),
                    Some(_) => return Err(expr.clone()),
                    None => None,
                };
                let field = only(&expr, K::StringInterpolationBody)?;
                let statement = only(&field, K::Statement)?;
                parts.push(Part::Value(resolve(
                    only(&statement, K::OperatorChain)?,
                    spec,
                )?));
            }
            _ => return Err(literal.clone()),
        }
    }
    Ok(parts)
}

fn named(node: &Node, expected: &str) -> bool {
    let mut iter = node
        .children_with_tokens()
        .filter_map(|t| t.into_token())
        .filter(|t| t.kind() == K::Identifier);
    iter.next().is_some_and(|t| t.text() == expected) && iter.next().is_none()
}

fn only(node: &Node, kind: K) -> Result<Node, Node> {
    let mut iter = node.children();
    match iter.next() {
        Some(n) if n.kind() == kind && iter.next().is_none() => Ok(n),
        _ => Err(node.clone()),
    }
}
