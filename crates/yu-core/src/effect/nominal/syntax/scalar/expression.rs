//! Expressions evaluated by the scalar client. Accumulate callees
//! outside-in, then emit one instruction per call, innermost first.
use super::super::{
    expressions::{argument, number, strip},
    operators::Infix,
};
use super::{
    Diagnostic, K, Name, Node, Prelude, Scope, Statement, Value, identifier, one, tokens,
    unsupported,
};
use crate::mono::predict::Expression;
use num_bigint::BigInt;

impl Scope<'_> {
    pub(super) fn emit(
        &self,
        body: &mut Vec<Statement>,
        calls: &mut Vec<u64>,
        dst: u64,
        node: &Node,
    ) -> Result<(), Diagnostic> {
        let mut base = strip(node)?;
        while let Some((head, arg)) = call(&base)? {
            calls.push(self.target(&head, None)?);
            base = strip(&arg)?;
        }
        let arg = self.term(&base)?;
        if let Some(first) = calls.pop() {
            body.push(Statement::Invoke(dst, first, arg));
            while let Some(i) = calls.pop() {
                body.push(Statement::Invoke(dst, i, Expression::Var(dst)));
            }
        } else {
            body.push(Statement::Let(dst, arg));
        }
        Ok(())
    }

    fn term(&self, chain: &Node) -> Result<Expression, Diagnostic> {
        if let Some(v) = self.lib.literal(chain)? {
            return Ok(Expression::Literal(v));
        }
        if let Some((left, op, right)) = self.lib.binary(chain)? {
            let a = Box::new(self.operand(&left)?);
            return Ok(match op {
                Infix::Add => Expression::Add(a, Box::new(self.operand(&right)?)),
                Infix::Sub => {
                    let Expression::Literal(Value::Num(n)) = self.operand(&right)? else {
                        return Err(unsupported(&right));
                    };
                    Expression::Add(a, Box::new(Expression::Literal(Value::Num(-n))))
                }
                Infix::Eq if number(&right)? == BigInt::ZERO => Expression::Zero(a),
                _ => return Err(unsupported(&right)),
            });
        }
        let id = super::super::one_value_name(chain)?;
        self.variable(&id)
    }

    fn operand(&self, node: &Node) -> Result<Expression, Diagnostic> {
        match node.kind() {
            K::ParenthesizedExpression => self.term(&strip(&one(node, K::OperatorChain)?)?),
            K::IntegerLiteral => Ok(Expression::Literal(Value::Num(number(node)?))),
            K::IdentifierExpression | K::NullfixOperatorUse => match boolean(node)? {
                Some(v) => Ok(Expression::Literal(v)),
                None => self.variable(node),
            },
            _ => Err(unsupported(node)),
        }
    }

    fn variable(&self, node: &Node) -> Result<Expression, Diagnostic> {
        match self.resolve(node, identifier(node)?)? {
            Name::Value(i) => Ok(Expression::Var(i)),
            _ => Err(unsupported(node)),
        }
    }
}

pub(super) fn call(chain: &Node) -> Result<Option<(Node, Node)>, Diagnostic> {
    let mut parts = chain.children();
    if let (Some(head), Some(arg), None) = (parts.next(), parts.next(), parts.next())
        && super::super::value_name(&head)
        && matches!(arg.kind(), K::MlArgument | K::CallTail)
    {
        return Ok(Some((head, argument(&arg)?)));
    }
    Ok(None)
}

fn boolean(node: &Node) -> Result<Option<Value>, Diagnostic> {
    Ok(match identifier(node)?.as_str() {
        "true" => Some(Value::Bit(true)),
        "false" => Some(Value::Bit(false)),
        _ => None,
    })
}

impl Prelude {
    pub(in super::super) fn literal(&self, chain: &Node) -> Result<Option<Value>, Diagnostic> {
        let mut parts = chain.children();
        let Some(first) = parts.next() else {
            return Err(unsupported(chain));
        };
        match (first.kind(), parts.next(), parts.next()) {
            (K::IntegerLiteral, None, None) => Ok(Some(Value::Num(number(&first)?))),
            (K::PrefixOperatorUse, Some(arg), None)
                if arg.kind() == K::IntegerLiteral
                    && tokens(&first)
                        .next()
                        .is_some_and(|t| self.is_negation(t.text())) =>
            {
                Ok(Some(Value::Num(self.integer(chain)?)))
            }
            (K::IdentifierExpression, None, None) => boolean(&first),
            _ => Ok(None),
        }
    }

    pub(in super::super) fn binary(
        &self,
        chain: &Node,
    ) -> Result<Option<(Node, Infix, Node)>, Diagnostic> {
        let mut parts = chain.children();
        if let (Some(a), Some(op), Some(b), None) =
            (parts.next(), parts.next(), parts.next(), parts.next())
            && op.kind() == K::InfixOperatorUse
        {
            return Ok(Some((a, self.binary_operator(&op)?, b)));
        }
        Ok(None)
    }

    pub(in super::super) fn binary_operator(&self, op: &Node) -> Result<Infix, Diagnostic> {
        let green = op.green();
        let (_, text) = super::super::spellings(&green)
            .next()
            .ok_or_else(|| unsupported(op))?;
        self.infix
            .get(text)
            .copied()
            .filter(|kind| *kind != Infix::Other)
            .ok_or_else(|| unsupported(op))
    }
}
