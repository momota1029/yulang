//! The method table and the script specializer read the same role members
//! and support the same spelling of associated outputs in an impl head.
use super::{Cause, Diagnostic, K, Node, acts, children, error, identifier, one};

#[cfg(test)]
pub(super) mod certificate;

pub(super) type Members<T = Option<Node>> = (T, Vec<(Node, Option<Node>)>);

pub(super) fn members(statements: impl Iterator<Item = Node>) -> Result<Members, Diagnostic> {
    let (mut outputs, methods) = declarations(statements)?;
    if outputs.len() > 1 {
        return Err(error(
            &outputs[0],
            Cause::Duplicate(identifier(&outputs[0])?),
        ));
    }
    Ok((outputs.pop(), methods))
}

pub(super) fn declarations(
    statements: impl Iterator<Item = Node>,
) -> Result<Members<Vec<Node>>, Diagnostic> {
    let mut outputs = Vec::new();
    let mut labels = std::collections::HashSet::new();
    let mut methods = vec![];
    for stmt in statements {
        if let Ok(ty) = one(&stmt, K::TypeDeclaration) {
            let name = identifier(&ty)?;
            if !labels.insert(name.clone()) {
                return Err(error(&ty, Cause::Duplicate(name)));
            }
            outputs.push(ty);
        } else {
            let (pat, body) =
                acts::member_binding(&one(&stmt, K::BindingStatement)?, &[K::OurKw, K::PubKw])?;
            // Method implementations go through ordinary expression inference
            // and evaluation, including lexical blocks with local bindings.
            let rhs = body
                .map(|n| {
                    let mut nodes = n.children();
                    match (nodes.next(), nodes.next()) {
                        (Some(x), None)
                            if matches!(x.kind(), K::OperatorChain | K::IndentedStatementBlock) =>
                        {
                            Ok(x)
                        }
                        _ => Err(super::unsupported(&n)),
                    }
                })
                .transpose()?;
            methods.push((pat, rhs));
        }
    }
    // Inspect all signatures after collecting the associated names,
    // including those declared below the method and in unused roles.
    if !labels.is_empty() {
        for (pattern, body) in &methods {
            if body.is_none() {
                for annotation in pattern
                    .children()
                    .filter(|n| n.kind() == K::PatternTypeAnnotation)
                {
                    permissions(&annotation, &labels)?;
                }
            }
        }
    }
    Ok((outputs, methods))
}

// §5.5, §6.1, MethodPermission.exact_check. A trailing row is a
// child of the arrow tail and belongs to its domain. A leading row
// belongs to the computation itself. Flip only when entering a domain.
fn permissions(
    annotation: &Node,
    labels: &std::collections::HashSet<String>,
) -> Result<(), Diagnostic> {
    let mut work = vec![(annotation.clone(), false)];
    while let Some((node, negative)) = work.pop() {
        if node.kind() == K::BracketRow && negative {
            for entry in node.children() {
                if identifier(&entry).is_ok_and(|name| labels.contains(&name)) {
                    return Err(error(&entry, Cause::InvalidHandler));
                }
            }
        }
        let arrow = node.kind() == K::TypeExpression
            && node
                .last_child()
                .is_some_and(|c| c.kind() == K::TypeArrowTail);
        for child in node.children() {
            let domain = if node.kind() == K::TypeArrowTail {
                child.kind() == K::BracketRow
            } else {
                arrow && !matches!(child.kind(), K::TypeArrowTail | K::BracketRow)
            };
            work.push((child, negative ^ domain));
        }
    }
    Ok(())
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
