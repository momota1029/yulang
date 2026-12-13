//! Keep a call's handler chain pending until the tail graph is complete.
use super::super::{Draft as Expr, Name, Scope};
use super::{
    Arm, Cause, Choice, Diagnostic, K, Methods, Node, Pending, Step, children, error, one, tokens,
    unsupported,
};
use crate::effect::{
    Instr, Mark, Pattern, Value,
    nominal::syntax::expressions::{argument, constant, number, strip},
};
use crate::recursive::branch::action::Action;

enum Receiver {
    Known(Action),
    Dynamic(Mark, Expr),
    Sequence(Expr, Vec<(Mark, bool)>),
    Forward(usize, Expr),
}

impl Methods {
    pub(in super::super) fn expression(
        &self,
        scope: &mut Scope<'_>,
        chain: &Node,
    ) -> Result<Expr, Diagnostic> {
        let mut steps = Vec::new();
        let recv = self.receiver(scope, chain, &mut steps)?;
        let apply = |mut a: Action| -> Result<Expr, Diagnostic> {
            for step in &steps {
                let id = self.choose(a.summary(), step)?;
                a = self.install(a, id, &step.site)?;
            }
            // A partial handler can leave requests for the caller.
            Ok(Expr::Action(Box::new(Pending::Local(a, chain.clone()))))
        };
        match recv {
            Receiver::Known(x) => apply(x),
            Receiver::Sequence(first, rest) if steps.is_empty() => {
                Ok(Expr::Action(Box::new(Pending::Sequence { first, rest })))
            }
            Receiver::Sequence(..) => Err(unsupported(chain)),
            Receiver::Dynamic(mark, test) => {
                let arm = |b| apply(start(Instr::Send(mark.clone(), b), chain)?);
                Ok(Expr::Branch(
                    Box::new(test),
                    Box::new(arm(true)?),
                    Box::new(arm(false)?),
                ))
            }
            Receiver::Forward(target, arg) => Ok(Expr::Action(Box::new(Pending::Consumer {
                target,
                arg,
                steps,
                site: chain.clone(),
            }))),
        }
    }

    fn receiver(
        &self,
        scope: &mut Scope<'_>,
        node: &Node,
        steps: &mut Vec<Step>,
    ) -> Result<Receiver, Diagnostic> {
        let chain = strip(node)?;
        let mut parts = chain.children().peekable();
        let head = parts.next().ok_or_else(|| unsupported(&chain))?;
        let recv = match head.kind() {
            K::ParenthesizedExpression
                if tokens(&head).map(|t| t.kind()).eq([K::LParen, K::RParen]) =>
            {
                self.receiver(scope, &one(&head, K::OperatorChain)?, steps)?
            }
            K::BracedStatementBlockExpression => self.sequence(scope, &head)?,
            K::IfExpression => Receiver::Known(start(self.conditional(&head)?, &head)?),
            K::IdentifierExpression if parts.peek().is_some_and(|n| n.kind() == K::PathTail) => {
                let (parent, name, arg) = self.call(&head, &mut parts)?;
                if let Some(&id) = self.scope.effect_methods.get(&(parent, self.name(&name)?)) {
                    let inner = self.receiver(scope, &arg, steps)?;
                    steps.push(Step {
                        choice: Choice::Explicit(id),
                        site: name,
                    });
                    inner
                } else {
                    let mark = self.operation(parent, &name)?;
                    match scope.expr(&arg)? {
                        Expr::Literal(super::super::Value::Bit(b)) => {
                            Receiver::Known(start(Instr::Send(mark, b), &name)?)
                        }
                        Expr::Literal(_) => return Err(error(&arg, Cause::InconsistentTypes)),
                        test => Receiver::Dynamic(mark, test),
                    }
                }
            }
            K::IntegerLiteral => {
                let n = number(&head)?
                    .try_into()
                    .map_err(|_| error(&head, Cause::IntegerRange))?;
                Receiver::Known(start(Instr::Lit(Value::Int(n)), &head)?)
            }
            K::IdentifierExpression
                if matches!(super::identifier(&head)?.as_str(), "true" | "false") =>
            {
                Receiver::Known(start(
                    Instr::Lit(Value::Bit(super::identifier(&head)? == "true")),
                    &head,
                )?)
            }
            K::IdentifierExpression => {
                let Some(arg) = parts.next() else {
                    return Err(unsupported(&chain));
                };
                let Name::Function(target) = scope.resolve(&head)? else {
                    return Err(unsupported(&head));
                };
                Receiver::Forward(target, scope.expr(&argument(&arg)?)?)
            }
            _ => return Err(unsupported(&head)),
        };
        for dot in parts {
            if dot.kind() != K::FieldTail
                || !tokens(&dot).map(|t| t.kind()).eq([K::Dot, K::Identifier])
            {
                return Err(unsupported(&dot));
            }
            steps.push(Step {
                choice: Choice::Dot(self.name(&dot)?),
                site: dot,
            });
        }
        Ok(recv)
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

    fn sequence(&self, scope: &mut Scope<'_>, block: &Node) -> Result<Receiver, Diagnostic> {
        let mut lines = super::acts::statements(block);
        let first = one(
            &lines.next().ok_or_else(|| unsupported(block))?,
            K::OperatorChain,
        )?;
        let mut rest = lines.map(|s| self.request(&one(&s, K::OperatorChain)?));
        if strip(&first)?
            .children()
            .nth(1)
            .is_some_and(|n| n.kind() == K::PathTail)
        {
            let expr = rest.try_fold(self.request(&first)?, |prev, next| {
                Ok(Instr::Seq(Box::new(prev), Box::new(next?)))
            })?;
            return Ok(Receiver::Known(start(expr, block)?));
        }
        let first = scope.expr(&first)?;
        let mut sends = Vec::new();
        for send in rest {
            let Instr::Send(mark, b) = send? else {
                return Err(unsupported(block));
            };
            sends.push((mark, b));
        }
        if sends.is_empty() {
            return Err(unsupported(block));
        }
        Ok(Receiver::Sequence(first, sends))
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
