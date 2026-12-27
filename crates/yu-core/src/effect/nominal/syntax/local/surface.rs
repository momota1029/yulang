//! Both local binding forms lower into the same statement sequence.
use super::super::{
    Cause, Diagnostic, K, Node,
    acts::empty_call,
    children, error,
    expressions::{argument, constant, strip},
    identifier, one, tokens, unsupported,
};
use super::Scope;
use crate::effect::{Value, field::callbacks::Body};
use std::collections::HashSet;

impl Scope<'_> {
    pub(super) fn explicit(&self, call: &Node) -> Result<(String, Node, Node), Diagnostic> {
        let [receiver, method, start, action] = children(
            call,
            [
                K::IdentifierExpression,
                K::PathTail,
                K::MlArgument,
                K::MlArgument,
            ],
        )?;
        sigil(&receiver, '&')?;
        let label = identifier(&method)?;
        if label != self.handler_name {
            return Err(error(&method, Cause::Unknown(label)));
        }
        let fun = one(&strip(&argument(&action)?)?, K::LambdaExpression)?;
        if !tokens(&fun).map(|t| t.kind()).eq([K::Backslash, K::Arrow]) {
            return Err(unsupported(&fun));
        }
        let [param, body] = children(&fun, [K::Pattern, K::OperatorChain])?;
        // The receiver labels the handler. Only the lambda parameter
        // binds the new reference in the body (§3c.6).
        let name = sigil(&one(&param, K::IdentifierPattern)?, '&')?;
        Ok((name, argument(&start)?, body))
    }

    pub(super) fn read(&self, line: &Node, names: &HashSet<String>) -> Result<(), Diagnostic> {
        if line.kind() != K::OperatorChain {
            return Err(unsupported(line));
        }
        if let Ok(name) = one(line, K::IdentifierExpression) {
            return lookup(&name, '$', names);
        }
        let [obj, method, unit] =
            children(line, [K::IdentifierExpression, K::FieldTail, K::CallTail])?;
        lookup(&obj, '&', names)?;
        let label = identifier(&method)?;
        if label != self.reader {
            return Err(error(&method, Cause::Unknown(label)));
        }
        empty_call(&unit)
    }

    pub(super) fn update(&self, line: &Node, names: &HashSet<String>) -> Result<Body, Diagnostic> {
        if line.kind() != K::OperatorChain {
            return Err(unsupported(line));
        }
        if let Ok([obj, assign]) = children(line, [K::IdentifierExpression, K::AssignmentTail]) {
            lookup(&obj, '&', names)?;
            if !tokens(&assign).map(|t| t.kind()).eq([K::Equals]) {
                return Err(unsupported(&assign));
            }
            let value = one(&assign, K::OperatorChain)?;
            return match constant(&value)? {
                Value::Int(x) => Ok(Body::Int(x)),
                Value::Bit(b) => Ok(Body::Bit(b)),
                _ => Err(unsupported(&value)),
            };
        }
        let mut parts = line.children();
        let Some(obj) = parts.next().filter(|n| n.kind() == K::IdentifierExpression) else {
            return Err(unsupported(line));
        };
        lookup(&obj, '&', names)?;
        let Some(method) = parts.next().filter(|n| n.kind() == K::FieldTail) else {
            return Err(unsupported(line));
        };
        let label = identifier(&method)?;
        if label != self.factory.field {
            return Err(error(&method, Cause::Unknown(label)));
        }
        let arg = parts.next().ok_or_else(|| error(line, Cause::Arity))?;
        if parts.next().is_some() {
            return Err(error(line, Cause::Arity));
        }
        self.prelude.callback(&arg)
    }
}

pub(super) fn binding(node: &Node, prefix: char) -> Result<(String, Node), Diagnostic> {
    if node.kind() != K::BindingStatement {
        return Err(unsupported(node));
    }
    let [header, body] = children(node, [K::BindingHeader, K::BindingBody])?;
    if !tokens(&header).map(|t| t.kind()).eq([K::MyKw, K::Equals]) {
        return Err(unsupported(&header));
    }
    let id = one(&one(&header, K::Pattern)?, K::IdentifierPattern)?;
    Ok((sigil(&id, prefix)?, one(&body, K::OperatorChain)?))
}

fn sigil(node: &Node, prefix: char) -> Result<String, Diagnostic> {
    let mut ids = tokens(node);
    let id = ids
        .next()
        .filter(|t| t.kind() == K::SigilIdentifier)
        .ok_or_else(|| unsupported(node))?;
    if ids.next().is_some() || node.children().next().is_some() {
        return Err(unsupported(node));
    }
    id.text()
        .strip_prefix(prefix)
        .map(str::to_owned)
        .ok_or_else(|| unsupported(node))
}

pub(super) fn lookup(node: &Node, prefix: char, names: &HashSet<String>) -> Result<(), Diagnostic> {
    let name = sigil(node, prefix)?;
    if names.contains(&name) {
        Ok(())
    } else {
        Err(error(node, Cause::Unknown(format!("{prefix}{name}"))))
    }
}
