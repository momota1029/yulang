//! Resolve one-field construction and a method that returns the
//! callback argument through a non-resuming operation (§4.6).
use super::super::expressions::{argument, strip};
use super::*;

pub(in crate::effect::nominal::syntax) struct Reader {
    pub field: String,
    pub family: String,
    pub handler: String,
    pub escape: String,
    pub abort: std::sync::Arc<str>,
}

impl Reader {
    pub(in crate::effect::nominal::syntax) fn parse(
        binding: &Node,
    ) -> Result<(String, Self), Diagnostic> {
        let (pat, body) = binding_parts(binding)?;
        let [r, label, empty] = children(
            &pat,
            [
                K::IdentifierPattern,
                K::PatternFieldTail,
                K::PatternCallTail,
            ],
        )?;
        empty_call(&empty)?;
        let expr = body.ok_or_else(|| unsupported(binding))?;
        let [parent, handler, action] = children(
            &expr,
            [
                K::IdentifierExpression,
                K::PathTail,
                K::ColonApplicationTail,
            ],
        )?;
        let block = one(&action, K::IndentedStatementBlock)?;
        let mut body = statements(&block);
        let call = one(
            &body.next().ok_or_else(|| unsupported(&block))?,
            K::OperatorChain,
        )?;
        let stop = one(
            &body.next().ok_or_else(|| unsupported(&block))?,
            K::OperatorChain,
        )?;
        if body.next().is_some() {
            return Err(unsupported(&block));
        }
        let abort = super::super::prelude::abort_message(&stop)?;
        let [obj, field, arg] = children(
            &call,
            [K::IdentifierExpression, K::FieldTail, K::MlArgument],
        )?;
        if identifier(&r)? != identifier(&obj)? {
            return Err(unsupported(&obj));
        }
        let (param, body) = lambda(&strip(&argument(&arg)?)?)?;
        let x = identifier(&param)?;
        let [p, op, v] = children(&body, [K::IdentifierExpression, K::PathTail, K::MlArgument])?;
        if x == "_" || identifier(&p)? != identifier(&parent)? || local(&argument(&v)?)? != x {
            return Err(unsupported(&body));
        }
        Ok((
            identifier(&label)?,
            Self {
                field: identifier(&field)?,
                family: identifier(&parent)?,
                handler: identifier(&handler)?,
                escape: identifier(&op)?,
                abort,
            },
        ))
    }
}

pub(in crate::effect::nominal::syntax) struct Construction {
    pub owner: Node,
    pub field: Node,
    pub lambda: Node,
    pub body: Node,
}

pub(in crate::effect::nominal::syntax) fn construction(
    expr: &Node,
) -> Result<Construction, Diagnostic> {
    let [owner, arg] = children(expr, [K::IdentifierExpression, K::MlArgument])?;
    let record = one(&argument(&arg)?, K::BracedStatementBlockExpression)?;
    let init = one(&one(&record, K::Statement)?, K::OperatorChain)?;
    let [label, rhs] = children(&init, [K::IdentifierExpression, K::ColonApplicationTail])?;
    let expr = one(&rhs, K::OperatorChain)?;
    let (lambda, body) = lambda(&expr)?;
    Ok(Construction {
        owner,
        field: label,
        lambda,
        body,
    })
}

pub(super) fn factory(act: &Act, expr: &Node) -> Result<Factory, Diagnostic> {
    let Construction {
        owner,
        field: label,
        lambda,
        body,
    } = construction(expr)?;
    let f = identifier(&lambda)?;
    let [save, operand] = children(&body, [K::IdentifierExpression, K::MlArgument])?;
    let invoke = strip(&argument(&operand)?)?;
    let [callee, payload] = children(&invoke, [K::IdentifierExpression, K::MlArgument])?;
    let read = strip(&argument(&payload)?)?;
    let [load, unit] = children(&read, [K::IdentifierExpression, K::CallTail])?;
    empty_call(&unit)?;
    if f == "_" || identifier(&callee)? != f || act.operations.contains_key(&f) {
        return Err(unsupported(&callee));
    }
    let load = act.operation(&load)?;
    let save = act.operation(&save)?;
    if (load.input, load.output) != (Ty::Unit, Ty::Param)
        || (save.input, save.output) != (Ty::Param, Ty::Unit)
    {
        return Err(unsupported(&body));
    }
    Ok(Factory {
        owner: identifier(&owner)?,
        field: identifier(&label)?,
        load: load.mark.clone(),
        save: save.mark.clone(),
    })
}

fn lambda(expr: &Node) -> Result<(Node, Node), Diagnostic> {
    let f = one(expr, K::LambdaExpression)?;
    if !tokens(&f)
        .map(|t| t.kind())
        .eq([K::Backslash, K::Identifier, K::Arrow])
    {
        return Err(unsupported(&f));
    }
    let body = one(&f, K::OperatorChain)?;
    Ok((f, body))
}
