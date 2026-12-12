//! Resolve one-field construction and a method that returns the
//! callback argument through a non-resuming operation (§4.6).
use super::super::expressions::{argument, strip};
use super::*;

pub(in crate::effect::nominal::syntax) struct Reader {
    pub field: String,
    pub family: String,
    pub handler: String,
    pub escape: String,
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
        let call = one(&action, K::OperatorChain)?;
        let [obj, field, arg] = children(
            &call,
            [K::IdentifierExpression, K::FieldTail, K::MlArgument],
        )?;
        if identifier(&r)? != identifier(&obj)? {
            return Err(unsupported(&obj));
        }
        let (x, body) = lambda(&strip(&argument(&arg)?)?)?;
        let [p, op, v] = children(&body, [K::IdentifierExpression, K::PathTail, K::MlArgument])?;
        if identifier(&p)? != identifier(&parent)? || local(&argument(&v)?)? != x {
            return Err(unsupported(&body));
        }
        Ok((
            identifier(&label)?,
            Self {
                field: identifier(&field)?,
                family: identifier(&parent)?,
                handler: identifier(&handler)?,
                escape: identifier(&op)?,
            },
        ))
    }
}

pub(super) fn factory(act: &Act, expr: &Node) -> Result<Factory, Diagnostic> {
    let [owner, arg] = children(expr, [K::IdentifierExpression, K::MlArgument])?;
    let record = one(&argument(&arg)?, K::BracedStatementBlockExpression)?;
    let init = one(&one(&record, K::Statement)?, K::OperatorChain)?;
    let [label, rhs] = children(&init, [K::IdentifierExpression, K::ColonApplicationTail])?;
    let (f, body) = lambda(&one(&rhs, K::OperatorChain)?)?;
    let [save, operand] = children(&body, [K::IdentifierExpression, K::MlArgument])?;
    let invoke = strip(&argument(&operand)?)?;
    let [callee, payload] = children(&invoke, [K::IdentifierExpression, K::MlArgument])?;
    let read = strip(&argument(&payload)?)?;
    let [load, unit] = children(&read, [K::IdentifierExpression, K::CallTail])?;
    empty_call(&unit)?;
    if identifier(&callee)? != f || act.operations.contains_key(&f) {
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

fn lambda(expr: &Node) -> Result<(String, Node), Diagnostic> {
    let f = one(expr, K::LambdaExpression)?;
    if !tokens(&f)
        .map(|t| t.kind())
        .eq([K::Backslash, K::Identifier, K::Arrow])
        || identifier(&f)? == "_"
    {
        return Err(unsupported(&f));
    }
    Ok((identifier(&f)?, one(&f, K::OperatorChain)?))
}
