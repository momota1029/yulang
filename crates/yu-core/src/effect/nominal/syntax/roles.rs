//! The method table and the script specializer read the same role members
//! and support the same spelling of associated outputs in an impl head.
use super::{Cause, Diagnostic, K, Node, acts, children, error, identifier, one};

pub(super) type Members = (Option<Node>, Vec<(Node, Option<Node>)>);

pub(super) fn members(statements: impl Iterator<Item = Node>) -> Result<Members, Diagnostic> {
    let mut output = None;
    let mut methods = vec![];
    for stmt in statements {
        if let Ok(ty) = one(&stmt, K::TypeDeclaration) {
            if let Some(prev) = output.replace(ty) {
                return Err(error(&prev, Cause::Duplicate(identifier(&prev)?)));
            }
        } else {
            methods.push(acts::member_parts(
                &one(&stmt, K::BindingStatement)?,
                &[K::OurKw, K::PubKw],
            )?);
        }
    }
    Ok((output, methods))
}

pub(super) fn inputs(head: &Node) -> Result<(Node, Option<Node>), Diagnostic> {
    if let Ok(arg) = one(head, K::TypeApplyArgument) {
        return Ok((one(&arg, K::TypeExpression)?, None));
    }
    let args = one(head, K::TypeCallTail)?;
    if let Ok([x, _]) = children(&args, [K::TypeExpression, K::TypeCallClose]) {
        return Ok((x, None));
    }
    let [x, y, _] = children(
        &args,
        [K::TypeExpression, K::TypeNamedArgument, K::TypeCallClose],
    )?;
    Ok((x, Some(y)))
}
