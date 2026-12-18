//! Resolve one-field construction and a method that returns the
//! callback argument through a non-resuming operation (§4.6).
use super::super::expressions::strip;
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
        let ([obj, field], arg) = application(&call, [K::IdentifierExpression, K::FieldTail])?;
        if identifier(&r)? != identifier(&obj)? {
            return Err(unsupported(&obj));
        }
        let (param, body) = lambda(&operand(&arg)?)?;
        let x = identifier(&param)?;
        let ([p, op], v) = application(&body, [K::IdentifierExpression, K::PathTail])?;
        if x == "_" || identifier(&p)? != identifier(&parent)? || local(&operand(&v)?)? != x {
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
    let ([owner], arg) = application(expr, [K::IdentifierExpression])?;
    let record = one(&operand(&arg)?, K::BracedStatementBlockExpression)?;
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
    let ([save], value) = application(&body, [K::IdentifierExpression])?;
    let ([callee], payload) = application(&operand(&value)?, [K::IdentifierExpression])?;
    let ([load], unit) = application(&operand(&payload)?, [K::IdentifierExpression])?;
    if unit.kind() == K::CallTail && unit.first_child().is_none() {
        empty_call(&unit)?;
    } else {
        empty_call(&one(
            &one(&unit, K::OperatorChain)?,
            K::ParenthesizedExpression,
        )?)?;
    }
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

// §3.3. The wrapper check depends on the callee and a single operand at
// each step. Preserve the tail until we know whether it can supply unit.
fn application<const N: usize>(
    expr: &Node,
    kinds: [K; N],
) -> Result<([Node; N], Node), Diagnostic> {
    let mut parts = expr.children();
    let head = kinds.map(|kind| parts.next().filter(|n| n.kind() == kind));
    let Some(tail) = parts.next() else {
        return Err(unsupported(expr));
    };
    if parts.next().is_some()
        || head.iter().any(Option::is_none)
        || !matches!(
            tail.kind(),
            K::MlArgument | K::CallTail | K::ColonApplicationTail
        )
    {
        return Err(unsupported(expr));
    }
    Ok((head.map(Option::unwrap), tail))
}

fn operand(tail: &Node) -> Result<Node, Diagnostic> {
    strip(&one(tail, K::OperatorChain)?)
}
