//! Resolve binders, tags and extra parameters once at the definition.
use super::super::{
    Cause, Diagnostic, K, Node,
    case_table::{self, Context, Fault, Plan},
    children,
    declarations::Scope,
    error, identifier, message, one, tokens, unsupported,
};
use super::{Field, Message, Part};
use crate::effect::nominal::{Error, Key};
use std::collections::HashMap;

pub(super) fn resolve(
    scope: &Scope,
    binding: &Node,
) -> Result<(String, Plan<Message>), Diagnostic> {
    if binding.kind() != K::BindingStatement {
        return Err(unsupported(binding));
    }
    let [head, body] = children(binding, [K::BindingHeader, K::BindingBody])?;
    if !tokens(&head).map(|t| t.kind()).eq([K::MyKw, K::Equals]) {
        return Err(unsupported(&head));
    }
    let pattern = one(&head, K::Pattern)?;
    let mut params = pattern.children();
    let id = params
        .next()
        .filter(|n| n.kind() == K::IdentifierPattern)
        .ok_or_else(|| unsupported(&pattern))?;
    let name = identifier(&id)?;
    if matches!(name.as_str(), "_" | "true" | "false" | "builtin")
        || scope.resolve(&id, None)?.is_some()
    {
        return Err(unsupported(&id));
    }
    let first = params.next().ok_or_else(|| error(&pattern, Cause::Arity))?;
    let subject = formal(scope, &first)?;
    let mut args = HashMap::new();
    for param in params {
        let x = formal(scope, &param)?;
        if x == subject || args.contains_key(&x) {
            return Err(error(&param, Cause::Duplicate(x)));
        }
        args.insert(x, args.len());
    }
    let case = one(&one(&body, K::OperatorChain)?, K::CaseExpression)?;
    let [value, block] = children(&case, [K::CaseScrutinee, K::CaseBlock])?;
    let receiver = one(&one(&value, K::OperatorChain)?, K::IdentifierExpression)?;
    if identifier(&receiver)? != subject {
        return Err(unsupported(&receiver));
    }
    Ok((name, case_table::lower(scope, &block, &args)?))
}

fn formal(scope: &Scope, node: &Node) -> Result<String, Diagnostic> {
    let name = scope.binding(node)?.ok_or_else(|| unsupported(node))?;
    if name == "builtin" {
        return Err(unsupported(node));
    }
    Ok(name)
}

impl Context for Scope {
    type Error = Diagnostic;
    type Message = Message;

    fn fail(&self, node: &Node, fault: Fault) -> Diagnostic {
        match fault {
            Fault::Unsupported => unsupported(node),
            Fault::Arity => error(node, Cause::Arity),
            Fault::WrongEnum => error(node, Cause::WrongEnum),
            Fault::Missing(owner, tag) => {
                let key = Key { owner, tag };
                let mut e = error(node, Cause::Type(Error::Missing(key)));
                e.constructor = self.qualified(key).map(String::into_boxed_str);
                e
            }
        }
    }

    fn resolve(&self, head: &Node, path: Option<&Node>) -> Result<(usize, usize), Diagnostic> {
        let key = self.resolve(head, path)?.ok_or_else(|| unsupported(head))?;
        Ok((key.owner, key.tag))
    }

    fn layout(&self, owner: usize) -> (usize, &[Option<usize>]) {
        self.layout(owner)
    }

    fn binder(&self, tail: &Node) -> Result<Option<String>, Diagnostic> {
        let name = self.binding(tail)?;
        if name.as_deref() == Some("builtin") {
            return Err(unsupported(tail));
        }
        Ok(name)
    }

    fn abort(
        &self,
        expr: &Node,
        binder: Option<&str>,
        args: &HashMap<String, usize>,
    ) -> Result<Message, Diagnostic> {
        let parts = message::parse(expr, |field| {
            let head = one(&field, K::IdentifierExpression).map_err(|_| field.clone())?;
            let name = identifier(&head).map_err(|_| head.clone())?;
            if Some(name.as_str()) == binder {
                Ok(Field::Payload)
            } else {
                args.get(&name).copied().map(Field::Arg).ok_or(head)
            }
        })
        .map_err(|node| unsupported(&node))?;
        Ok(parts
            .into_iter()
            .map(|part| match part {
                message::Part::Text(s) => Part::Text(s),
                message::Part::Value(x) => Part::Value(x),
            })
            .collect())
    }
}
