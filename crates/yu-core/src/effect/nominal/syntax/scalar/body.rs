//! Map each unary declaration to the recursive scalar calculus.
//! Every arm, including those not reached by the sample arguments,
//! goes through the group's ordinary constraint generator.
use super::super::{
    expressions::{number, strip},
    operators::Infix,
};
use super::{
    Diagnostic, K, Name, Node, Scope, children, expression::call, identifier, one, unsupported,
};
use crate::recursive::{Action, Arg, Body};
use num_bigint::BigInt;

impl Scope<'_> {
    pub(super) fn body(&self, param: &str, node: &Node) -> Result<Body, Diagnostic> {
        let chain = strip(node)?;
        let Ok(branch) = one(&chain, K::IfExpression) else {
            return Ok(Body::One(self.action(param, &chain)?));
        };
        let [yes, no] = children(&branch, [K::IfArm, K::ElseArm])?;
        let [cond, a] = children(&yes, [K::Condition, K::OperatorChain])?;
        let b = one(&no, K::OperatorChain)?;
        let test = strip(&one(&cond, K::OperatorChain)?)?;
        if !self.test(param, &test, Infix::Eq, 0)? {
            return Err(unsupported(&cond));
        }
        Ok(Body::IfZero(
            self.action(param, &strip(&a)?)?,
            self.action(param, &strip(&b)?)?,
        ))
    }

    fn test(&self, param: &str, chain: &Node, op: Infix, n: u8) -> Result<bool, Diagnostic> {
        let Some((a, kind, b)) = self.lib.binary(chain)? else {
            return Ok(false);
        };
        Ok(kind == op
            && a.kind() == K::IdentifierExpression
            && identifier(&a)? == param
            && number(&b)? == BigInt::from(n))
    }

    fn action(&self, param: &str, node: &Node) -> Result<Action, Diagnostic> {
        if let Some((name, operand)) = call(node)? {
            return Ok(Action::Call(
                self.target(&name, Some(param))?,
                self.arg(param, &strip(&operand)?)?,
            ));
        }
        Ok(Action::Ret(self.arg(param, node)?))
    }

    fn arg(&self, param: &str, node: &Node) -> Result<Arg, Diagnostic> {
        if let Some(v) = self.lib.literal(node)? {
            return Ok(Arg::Literal(v));
        }
        if self.test(param, node, Infix::Sub, 1)? {
            return Ok(Arg::Dec);
        }
        let atom = one(node, K::IdentifierExpression)?;
        let name = identifier(&atom)?;
        if name == param {
            return Ok(Arg::Input);
        }
        if let Name::Value(i) = self.resolve(&atom, name)?
            && let Some(v) = self.constants.get(&i)
        {
            return Ok(Arg::Literal(v.clone()));
        }
        Err(unsupported(&atom))
    }
}
