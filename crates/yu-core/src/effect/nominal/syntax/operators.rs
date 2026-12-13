//! Resolve the method used by a binary operator in the imported prelude.
//! This fragment only specializes the scalar integer implementations.
use super::{Diagnostic, K, Node, children, identifier, one, tokens, unsupported};
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Infix {
    Add,
    Sub,
    Eq,
    Other,
}

pub(super) fn load(
    table: &mut HashMap<String, Infix>,
    header: &Node,
    rhs: &Node,
) -> Result<(), Diagnostic> {
    let mut kinds = tokens(header).map(|t| t.kind());
    if kinds.next() != Some(K::PubKw) {
        return Err(unsupported(header));
    }
    match (kinds.next(), kinds.next(), kinds.next()) {
        (Some(K::PrefixKw), Some(K::Equals), None) => {
            let [owner, name] = children(rhs, [K::IdentifierExpression, K::PathTail])?;
            if identifier(&owner)? != "builtin" || identifier(&name)? != "negate" {
                return Err(unsupported(rhs));
            }
        }
        (Some(K::InfixKw), Some(K::Equals), None) => {
            let [name, _, _] =
                children(header, [K::OperatorName, K::BindingPower, K::BindingPower])?;
            let symbol = tokens(&name)
                .find(|t| t.kind() == K::Operator)
                .ok_or_else(|| unsupported(&name))?;
            let (x, inner) = parameter(rhs)?;
            let (y, body) = parameter(&inner)?;
            let [recv, field, arg] = children(
                &body,
                [K::IdentifierExpression, K::FieldTail, K::MlArgument],
            )?;
            let arg = one(&one(&arg, K::OperatorChain)?, K::IdentifierExpression)?;
            if x == y || identifier(&recv)? != x || identifier(&arg)? != y {
                return Err(unsupported(&body));
            }
            let op = match identifier(&field)?.as_str() {
                "add" => Infix::Add,
                "sub" => Infix::Sub,
                "eq" => Infix::Eq,
                // An unrelated forwarded method still declares a valid fixity.
                // Check scalar support at the operator use, keeping duplicate checks here.
                _ => Infix::Other,
            };
            if table.insert(symbol.text().into(), op).is_some() {
                return Err(unsupported(header));
            }
        }
        _ => return Err(unsupported(header)),
    }
    Ok(())
}

fn parameter(rhs: &Node) -> Result<(String, Node), Diagnostic> {
    let lambda = one(rhs, K::LambdaExpression)?;
    if !tokens(&lambda)
        .map(|t| t.kind())
        .eq([K::Backslash, K::Identifier, K::Arrow])
    {
        return Err(unsupported(&lambda));
    }
    let name = identifier(&lambda)?;
    if matches!(name.as_str(), "_" | "true" | "false") {
        return Err(unsupported(&lambda));
    }
    Ok((name, one(&lambda, K::OperatorChain)?))
}
