//! Feed the checked row to the next dot. Only the whole expression must
//! be closed. Explicit calls bypass selection, never permission checks.
use super::{
    Arm, Cause, Diagnostic, Handler, K, Methods, Node, children, error, identifier, one, tokens,
    unknown, unsupported,
};
use crate::{
    effect::{
        Instr, Pattern, Value,
        nominal::syntax::expressions::{argument, constant, strip},
    },
    method::{Selection, Target},
    recursive::branch::{
        Expr,
        action::{Action, Error},
    },
};

impl Methods {
    pub(in super::super) fn closed(&self, chain: &Node, fuel: usize) -> Result<Expr, Diagnostic> {
        let closed = self.action(chain)?.close(fuel).map_err(|cause| {
            error(
                chain,
                match cause {
                    Error::Unhandled(mark) => Cause::Unhandled(mark),
                    _ => Cause::InvalidHandler,
                },
            )
        })?;
        Ok(Expr::Action(Box::new(closed)))
    }

    fn action(&self, node: &Node) -> Result<Action, Diagnostic> {
        let chain = strip(node)?;
        let mut parts = chain.children();
        let head = parts.next().ok_or_else(|| unsupported(&chain))?;
        let mut current = match head.kind() {
            K::ParenthesizedExpression
                if tokens(&head).map(|t| t.kind()).eq([K::LParen, K::RParen]) =>
            {
                self.action(&one(&head, K::OperatorChain)?)?
            }
            K::BracedStatementBlockExpression => start(self.sequence(&head)?, &head)?,
            K::IfExpression => start(self.conditional(&head)?, &head)?,
            K::IdentifierExpression => {
                let (parent, name, arg) = self.call(&head, &mut parts)?;
                if let Some(&id) = self.scope.effect_methods.get(&(parent, self.name(&name)?)) {
                    self.bodies[id as usize].apply(self.action(&arg)?, &name)?
                } else {
                    start(self.send(parent, &name, &arg)?, &name)?
                }
            }
            _ => return Err(unsupported(&head)),
        };
        for dot in parts {
            if dot.kind() != K::FieldTail
                || !tokens(&dot).map(|t| t.kind()).eq([K::Dot, K::Identifier])
            {
                return Err(unsupported(&dot));
            }
            // No role or value declarations in this closed source fragment.
            let id = match current.resolve(&self.scope, self.name(&dot)?, |_| []) {
                Selection::Unique(Target::Effect(_, id)) => id,
                Selection::Ambiguous => {
                    return Err(error(&dot, Cause::Ambiguous(identifier(&dot)?)));
                }
                _ => return Err(unknown(&dot)),
            };
            current = self.bodies[id as usize].apply(current, &dot)?;
        }
        Ok(current)
    }

    fn call(
        &self,
        head: &Node,
        parts: &mut impl Iterator<Item = Node>,
    ) -> Result<(u64, Node, Node), Diagnostic> {
        let name = parts
            .next()
            .filter(|n| n.kind() == K::PathTail)
            .ok_or_else(|| unsupported(head))?;
        let arg = parts.next().ok_or_else(|| error(&name, Cause::Arity))?;
        Ok((self.parent(head)?, name, argument(&arg)?))
    }

    pub(super) fn request(&self, node: &Node) -> Result<Instr, Diagnostic> {
        let chain = strip(node)?;
        let mut parts = chain.children();
        let head = parts
            .next()
            .filter(|n| n.kind() == K::IdentifierExpression)
            .ok_or_else(|| unsupported(&chain))?;
        let (parent, name, arg) = self.call(&head, &mut parts)?;
        if parts.next().is_some() {
            return Err(unsupported(&chain));
        }
        self.send(parent, &name, &arg)
    }

    fn send(&self, parent: u64, name: &Node, arg: &Node) -> Result<Instr, Diagnostic> {
        Ok(Instr::Send(self.operation(parent, name)?, bit(arg)?))
    }

    fn sequence(&self, block: &Node) -> Result<Instr, Diagnostic> {
        let mut requests =
            super::acts::statements(block).map(|s| self.request(&one(&s, K::OperatorChain)?));
        let first = requests.next().ok_or_else(|| unsupported(block))??;
        requests.try_fold(first, |prev, next| {
            Ok(Instr::Seq(Box::new(prev), Box::new(next?)))
        })
    }

    fn conditional(&self, node: &Node) -> Result<Instr, Diagnostic> {
        let [yes, no] = children(node, [K::IfArm, K::ElseArm])?;
        let [test, left] = children(&yes, [K::Condition, K::OperatorChain])?;
        let right = one(&no, K::OperatorChain)?;
        let choice = bit(&one(&test, K::OperatorChain)?)?;
        let arm = |flag, body| Arm {
            target: None,
            pattern: Pattern::Bit(flag),
            body,
            guard: None,
        };
        Ok(Instr::Cases(
            Box::new(Instr::Lit(Value::Bit(choice))),
            vec![
                arm(true, self.request(&left)?),
                arm(false, self.request(&right)?),
            ],
        ))
    }
}

fn bit(arg: &Node) -> Result<bool, Diagnostic> {
    match constant(arg)? {
        Value::Bit(b) => Ok(b),
        _ => Err(error(arg, Cause::InconsistentTypes)),
    }
}

fn start(instr: Instr, site: &Node) -> Result<Action, Diagnostic> {
    Action::new(instr, &|_, _| false).map_err(|_| error(site, Cause::InvalidHandler))
}

impl Handler {
    fn apply(&self, input: Action, site: &Node) -> Result<Action, Diagnostic> {
        input
            .install(self.ops.clone(), self.values.clone(), &|_, p| {
                self.permit.allows(p)
            })
            .map_err(|_| error(site, Cause::InvalidHandler))
    }
}
