//! A user-constructed field may supply zero, one or several values.
//! All calls constrain the same argument type. A successful escape
//! discards the rest of the calls and the final abort (Fatal.first).
use super::super::{
    acts::{construction, empty_call, statements},
    children,
    expressions::argument,
    identifier, tokens,
};
use super::*;

pub(super) fn plain(stmt: &Node) -> bool {
    stmt.children()
        .next()
        .and_then(|h| one(&h, K::Pattern).ok())
        .and_then(|p| one(&p, K::IdentifierPattern).ok())
        .is_some_and(|id| identifier(&id).is_ok())
}

impl Scope<'_> {
    pub(super) fn direct(
        &self,
        root: &Node,
        target: Term,
        mut problem: Problem,
    ) -> Result<Exit<Program>, Diagnostic> {
        let [binding, read] = children(root, [K::BindingStatement, K::OperatorChain])?;
        let [head, body] = children(&binding, [K::BindingHeader, K::BindingBody])?;
        if !tokens(&head).map(|t| t.kind()).eq([K::MyKw, K::Equals]) {
            return Err(unsupported(&head));
        }
        let id = one(&one(&head, K::Pattern)?, K::IdentifierPattern)?;
        let name = identifier(&id)?;
        if matches!(name.as_str(), "_" | "true" | "false")
            || self.prelude.exports.resolve(&id, None)?.is_some()
        {
            return Err(unsupported(&id));
        }
        let ctor = construction(&one(&body, K::OperatorChain)?)?;
        demand(&ctor.owner, &self.factory.owner)?;
        demand(&ctor.field, &self.factory.field)?;
        let [receiver, method, unit] =
            children(&read, [K::IdentifierExpression, K::FieldTail, K::CallTail])?;
        demand(&receiver, &name)?;
        demand(&method, self.reader)?;
        empty_call(&unit)?;

        let param = identifier(&ctor.lambda)?;
        if matches!(param.as_str(), "true" | "false")
            || self.prelude.exports.resolve(&ctor.lambda, None)?.is_some()
        {
            return Err(unsupported(&ctor.body));
        }
        let mut first = None;
        if let Ok(block) = one(&ctor.body, K::BracedStatementBlockExpression) {
            let mut lines = statements(&block).peekable();
            if lines.peek().is_none() {
                return Err(unsupported(&block));
            }
            while let Some(line) = lines.next() {
                let expr = one(&line, K::OperatorChain)?;
                if lines.peek().is_none() {
                    unit_value(&expr)?;
                    break;
                }
                if param == "_" {
                    return Err(unsupported(&expr));
                }
                let [callee, arg] = children(&expr, [K::IdentifierExpression, K::MlArgument])?;
                demand(&callee, &param)?;
                let value = literal(
                    &argument(&arg)?,
                    self.field.expected.input.clone(),
                    &mut problem,
                )?;
                first.get_or_insert(value);
            }
        } else {
            unit_value(&ctor.body)?;
        }
        problem
            .inequalities
            .push((self.field.expected.input.clone(), target));
        closed(root, problem, Exit::require(first, || self.abort.clone()))
    }
}

fn unit_value(expr: &Node) -> Result<(), Diagnostic> {
    empty_call(&one(expr, K::ParenthesizedExpression)?)
}

fn demand(node: &Node, name: &str) -> Result<(), Diagnostic> {
    let actual = identifier(node)?;
    if actual == name {
        Ok(())
    } else {
        Err(error(node, Cause::Unknown(actual)))
    }
}
