//! Project a sum of reinstalls. The hole in each numeric expression
//! must be a single application of the lexical continuation.
use super::super::super::context::{Report, Scalar, Shots};
use super::*;

pub(super) fn read(d: &Driver<'_>, f: &Definition, graph: &str) -> Option<Box<Report>> {
    let [
        Param::Pattern {
            node,
            computation: true,
            ..
        },
    ] = f.params.as_slice()
    else {
        return None;
    };
    let action = selection::binder(node)?;
    let ty = one(&node.last_child()?, K::TypeExpression).ok()?;
    let Permission::Only(allowed) = d.effects.catalog.permission(&annotation(&ty)?).ok()? else {
        return None;
    };
    let chain = condition::body(f.body.clone()).ok()?;
    let catch = one(&strip(&chain).ok()?, K::CatchExpression).ok()?;
    let [target, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock]).ok()?;
    let h = d.effects.catalog.inline_handler(&block).ok()??;
    let [op] = h.operations.as_slice() else {
        return None;
    };
    if selection::reference(&one(&target, K::OperatorChain).ok()?)? != action
        || op.k == action
        || op.k == "_"
        || op.arm.guard.is_some()
        || op.arm.pattern.is_some()
        || op.payload != Payload::Scalar(Bound::UNIT)
        || op.reply != Payload::Scalar(Bound::scalar(Base::Int))
    {
        return None;
    }
    let mut env = ArmScope {
        d,
        f,
        action,
        state: None,
        k: &op.k,
        unit_reply: false,
        action_first: true,
    };
    let arm = strip(&condition::body(op.arm.body.clone()).ok()?).ok()?;
    let nodes = arm.children().collect::<Vec<_>>();
    let expr = env.installs(condition::parse_in(d.lib, d.link, &nodes, &arm).ok()?)?;
    let value = match h.values.as_slice() {
        [] => Scalar::Hole,
        [val] if val.guard.is_none() => {
            let v = identifier(&one(val.pattern.as_ref()?, K::IdentifierPattern).ok()?).ok()?;
            if v == "_" {
                return None;
            }
            env.state = Some(v);
            env.context_chain(&condition::body(val.body.clone()).ok()?, &mut None)?
        }
        _ => return None,
    };
    Some(Box::new(Report {
        graph: graph.into(),
        allowed,
        keys: d.effects.catalog.sequence_keys()?.1,
        target: op.key,
        expr,
        value,
    }))
}

impl ArmScope<'_, '_> {
    fn installs(&self, group: Group<'_>) -> Option<Shots> {
        match group {
            Group::Binary(Infix::Add, a, b) => Some(Shots::Add(
                Box::new(self.installs(*a)?),
                Box::new(self.installs(*b)?),
            )),
            Group::Operand([head, tail])
                if head.kind() == K::IdentifierExpression
                    && matches!(tail.kind(), K::MlArgument | K::CallTail) =>
            {
                let name = identifier(head).ok()?;
                if name == self.k || name == self.action {
                    return None;
                }
                let target = self
                    .d
                    .dependency(self.f, &tokens(head).next()?)?
                    .row_definition()?;
                if !std::ptr::eq(self.f, target.as_ref()) {
                    return None;
                }
                let args = apply::Arguments::read(tail).ok()?;
                let [(None, action)] = args.items.as_slice() else {
                    return None;
                };
                let mut reply = None;
                let after = self.context_chain(action, &mut reply)?;
                Some(Shots::Install(reply?, after))
            }
            _ => None,
        }
    }

    fn context_chain(&self, n: &Node, reply: &mut Option<u64>) -> Option<Scalar> {
        let nodes = strip(n).ok()?.children().collect::<Vec<_>>();
        self.context_group(
            condition::parse_in(self.d.lib, self.d.link, &nodes, n).ok()?,
            reply,
        )
    }

    fn context_group(&self, g: Group<'_>, reply: &mut Option<u64>) -> Option<Scalar> {
        match g {
            Group::Binary(op @ (Infix::Add | Infix::Mul), a, b) => {
                let make = if op == Infix::Add {
                    Scalar::Add
                } else {
                    Scalar::Mul
                };
                Some(make(
                    Box::new(self.context_group(*a, reply)?),
                    Box::new(self.context_group(*b, reply)?),
                ))
            }
            Group::Operand([n]) if n.kind() == K::ParenthesizedExpression => {
                self.context_chain(&one(n, K::OperatorChain).ok()?, reply)
            }
            Group::Operand([n]) if n.kind() == K::IntegerLiteral => {
                Some(Scalar::Lit(tokens(n).next()?.text().parse().ok()?))
            }
            Group::Operand([n])
                if n.kind() == K::IdentifierExpression
                    && self.state.as_ref() == Some(&identifier(n).ok()?) =>
            {
                Some(Scalar::Hole)
            }
            Group::Operand([head, arg])
                if self.state.is_none()
                    && reply.is_none()
                    && head.kind() == K::IdentifierExpression
                    && identifier(head).ok()? == self.k
                    && matches!(arg.kind(), K::MlArgument | K::CallTail) =>
            {
                let args = apply::Arguments::read(arg).ok()?;
                let [(None, value)] = args.items.as_slice() else {
                    return None;
                };
                let v = one(&strip(value).ok()?, K::IntegerLiteral).ok()?;
                *reply = Some(tokens(&v).next()?.text().parse().ok()?);
                Some(Scalar::Hole)
            }
            _ => None,
        }
    }
}
