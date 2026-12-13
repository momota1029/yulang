//! Check the catch parameter and every arm, including unused methods.
use super::{
    Arm, Cause, Diagnostic, Handler, K, Methods, Node, Permission, children, error, identifier,
    one, plain_type, tokens, unsupported,
};
use crate::effect::{
    Instr, Pattern, Value,
    nominal::syntax::expressions::{argument, constant, scalar, strip},
};

impl Methods {
    pub(super) fn handler(
        &self,
        parent: u64,
        args: &Node,
        rhs: &Node,
    ) -> Result<Handler, Diagnostic> {
        let [param, ty] = children(
            &one(args, K::Pattern)?,
            [K::IdentifierPattern, K::PatternTypeAnnotation],
        )?;
        let param = binder(&param)?;
        let permit = self.permission(&ty)?;
        let catch = one(&strip(rhs)?, K::CatchExpression)?;
        let [receiver, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock])?;
        let receiver = strip(&one(&receiver, K::OperatorChain)?)?;
        if param == "_" || identifier(&one(&receiver, K::IdentifierExpression)?)? != param {
            return Err(error(&receiver, Cause::InvalidHandler));
        }
        let mut ops = vec![];
        let mut values = vec![];
        for arm in block
            .children()
            .filter(|n| n.kind() != K::CatchArmSeparator)
        {
            if arm.kind() != K::CatchArm {
                return Err(unsupported(&arm));
            }
            if let Ok([pat, expr]) = children(&arm, [K::Pattern, K::OperatorChain]) {
                let x = binder(&one(&pat, K::IdentifierPattern)?)?;
                let body = self.reply(&expr, &x, None)?;
                values.push(Arm {
                    target: None,
                    pattern: Pattern::Bind,
                    body,
                    guard: None,
                });
                continue;
            }
            let [pat, k, expr] = children(&arm, [K::Pattern, K::Pattern, K::OperatorChain])?;
            let k = binder(&one(&k, K::IdentifierPattern)?)?;
            let (owner, name, arg) = self.operation_pattern(parent, &pat)?;
            let target = self.operation(owner, &name)?;
            if !permit.allows(owner) {
                return Err(error(&pat, Cause::InvalidHandler));
            }
            let x = identifier(&one(&one(&arg, K::Pattern)?, K::IdentifierPattern)?)?;
            let pattern = match x.as_str() {
                "true" => Pattern::Bit(true),
                "false" => Pattern::Bit(false),
                _ => Pattern::Bind,
            };
            if x == k && k != "_" {
                return Err(error(&pat, Cause::Duplicate(x)));
            }
            let body = self.reply(&expr, &x, (k != "_").then_some(k.as_str()))?;
            ops.push(Arm {
                target: Some(target),
                pattern,
                body,
                guard: None,
            });
        }
        Ok(Handler {
            permit,
            ops,
            values,
        })
    }

    fn operation_pattern(&self, parent: u64, pat: &Node) -> Result<(u64, Node, Node), Diagnostic> {
        let mut parts = pat.children().peekable();
        let head = parts
            .next()
            .filter(|n| n.kind() == K::IdentifierPattern)
            .ok_or_else(|| unsupported(pat))?;
        let (owner, label) = match parts.next_if(|n| n.kind() == K::PatternPathTail) {
            Some(tail) => (self.parent(&head)?, tail),
            None => (parent, head),
        };
        let arg = parts
            .next()
            .filter(|n| matches!(n.kind(), K::PatternMlApplicationTail | K::PatternCallTail))
            .ok_or_else(|| unsupported(pat))?;
        if parts.next().is_some() {
            return Err(unsupported(pat));
        }
        Ok((owner, label, arg))
    }

    fn permission(&self, ty: &Node) -> Result<Permission, Diagnostic> {
        let ty = one(ty, K::TypeExpression)?;
        if !tokens(&ty).map(|t| t.kind()).eq([K::Identifier]) || identifier(&ty)? != "_" {
            return Err(unsupported(&ty));
        }
        let row = one(&ty, K::BracketRow).map_err(|_| error(&ty, Cause::InvalidHandler))?;
        let effect = one(&row, K::TypeExpression)?;
        Ok(if plain_type(&effect)? == "_" {
            Permission::Glob
        } else {
            Permission::Only(vec![self.parent(&effect)?])
        })
    }

    fn reply(&self, expr: &Node, x: &str, k: Option<&str>) -> Result<Instr, Diagnostic> {
        let chain = strip(expr)?;
        let mut nodes = chain.children();
        if let (Some(head), Some(tail)) = (nodes.next(), nodes.next()) {
            if tail.kind() == K::PathTail {
                return self.request(&chain);
            }
            if head.kind() == K::IdentifierExpression
                && nodes.next().is_none()
                && Some(identifier(&head)?.as_str()) == k
            {
                let Value::Int(n) = constant(&argument(&tail)?)? else {
                    return Err(error(&tail, Cause::InconsistentTypes));
                };
                return Ok(Instr::Resume(0, n));
            }
            return Err(unsupported(&chain));
        }
        scalar(&chain, Some(x))
    }
}

fn binder(node: &Node) -> Result<String, Diagnostic> {
    let name = identifier(node)?;
    if matches!(name.as_str(), "true" | "false") {
        return Err(unsupported(node));
    }
    Ok(name)
}
