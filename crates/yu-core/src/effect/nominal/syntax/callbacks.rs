//! Lower calls on a known receiver. Only closed scalar lambdas enter
//! this path. Resolution and type checking precede ABI selection.
use super::{
    Argument, Cause, Diagnostic, FieldError, K, Node, Prelude, error,
    expressions::{argument, strip},
    identifier, one, parse, tokens, unsupported,
};
use crate::{
    effect::{
        Instr, Value,
        field::callbacks::{Batch, Body, Calls},
    },
    interval::Problem,
};
use std::sync::Arc;

pub struct Receiver<'a> {
    pub binding: &'a str,
    pub owner: &'a str,
    pub args: &'a [Argument],
}

impl Prelude {
    pub(super) fn callback(&self, arg: &Node) -> Result<Body, Diagnostic> {
        let expr = strip(&argument(arg)?)?;
        let lambda = one(&expr, K::LambdaExpression)?;
        Ok(match self.exports.lambda(&lambda)? {
            Instr::Read(0) => Body::Input,
            Instr::Lit(Value::Int(x)) => Body::Int(x),
            Instr::Lit(Value::Bit(x)) => Body::Bit(x),
            _ => return Err(unsupported(&lambda)),
        })
    }

    /// The receiver and ambient inequalities come from the enclosing scope.
    /// All calls on the receiver share one interval solution.
    pub fn compile_callbacks(
        &self,
        text: Arc<str>,
        receiver: Receiver<'_>,
        problem: Problem,
    ) -> Result<Calls, Diagnostic> {
        let root = parse(text)?;
        let owner = self
            .exports
            .structures
            .get(receiver.owner)
            .ok_or_else(|| error(&root, Cause::Field(FieldError::UnknownOwner)))?;
        let mut batch = Batch::new(problem);
        let mut calls = root.children().peekable();
        if calls.peek().is_none() {
            return Err(unsupported(&root));
        }
        for call in calls {
            let (label, arg) = projection(&call, receiver.binding)?;
            let name = identifier(&label)?;
            let slot = owner
                .slot(&name)
                .ok_or_else(|| error(&label, Cause::Unknown(name.clone())))?;
            let body = self.callback(&arg)?;
            batch
                .push(slot, body, || owner.field(&name, receiver.args))
                .map_err(|e| error(&label, Cause::Field(e)))?;
        }
        batch
            .solve()
            .ok_or_else(|| error(&root, Cause::InconsistentTypes))
    }
}

fn projection(chain: &Node, expected: &str) -> Result<(Node, Node), Diagnostic> {
    if chain.kind() != K::OperatorChain || tokens(chain).next().is_some() {
        return Err(unsupported(chain));
    }
    let mut parts = chain.children();
    let Some(head) = parts.next().filter(|n| n.kind() == K::IdentifierExpression) else {
        return Err(unsupported(chain));
    };
    let mut names = tokens(&head);
    let Some(id) = names.next().filter(|t| {
        t.kind() == K::Identifier || t.kind() == K::SigilIdentifier && t.text().starts_with('&')
    }) else {
        return Err(unsupported(&head));
    };
    if names.next().is_some() || head.children().next().is_some() {
        return Err(unsupported(&head));
    }
    if id.text() != expected {
        return Err(error(&head, Cause::Unknown(id.text().to_owned())));
    }
    let Some(label) = parts.next().filter(|n| n.kind() == K::FieldTail) else {
        return Err(unsupported(chain));
    };
    let arg = parts.next().ok_or_else(|| error(chain, Cause::Arity))?;
    if parts.next().is_some()
        || label.children().next().is_some()
        || !tokens(&label).map(|t| t.kind()).eq([K::Dot, K::Identifier])
    {
        return Err(unsupported(chain));
    }
    Ok((label, arg))
}
