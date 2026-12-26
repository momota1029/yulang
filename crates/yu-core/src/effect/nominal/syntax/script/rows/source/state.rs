//! Test-only export of the integer fragment of ScriptStateSource.
//! Use the same declarations, operation keys, argument reader and
//! operator grouping as inference. Only numbers and fixed constructors
//! enter the report. An unsupported expression invalidates the report.
use super::*;
use crate::effect::nominal::syntax::{children, expressions::strip};
mod callback;
mod exchange;
mod family;
mod guarded;
mod installs;
mod reply;
mod selection;

pub(super) fn attach(mut schemes: Vec<Scheme>, fs: &[&Definition], d: &Driver<'_>) -> Vec<Scheme> {
    if let ([scheme], [f]) = (schemes.as_mut_slice(), fs) {
        if scheme.multiplicity_report.is_some() {
            scheme.guard_syntax = guarded::read(d, f).map(Box::new);
        }
        if let Some(report) = scheme.family_report.take() {
            scheme.family_report = family::read(d, f, &report);
        }
        if let Some(report) = &mut scheme.callback_state {
            if scheme.fresh_callbacks.is_empty() {
                report.source = callback::read(d, f, report, false);
            } else {
                report.payload_source = callback::read(d, f, report, true);
            }
        }
        let local = scheme.local_report.take();
        let exchange = scheme
            .state_report
            .as_deref()
            .and_then(|g| exchange::read(d, f, g, local.as_deref()));
        if local.is_some() {
            scheme.local_report = exchange;
        } else {
            scheme.exchange_report = exchange;
        }
        scheme.reply_report = scheme
            .state_report
            .as_deref()
            .and_then(|g| reply::read(d, f, g));
        scheme.context_report = scheme
            .state_report
            .as_deref()
            .and_then(|g| installs::read(d, f, g));
        scheme.sequence = sequence::read(d, f, scheme.state_report.as_deref()).map(Box::new);
        if let Some(graph) = scheme.branches_report.take() {
            scheme.branches_report = selection::attach(d, f, &graph);
        }
        scheme.state_report = scheme.state_report.take().and_then(|graph| {
            if f.params.len() == 1 {
                scheme.arithmetic_report.as_deref().and_then(|vars| {
                    let source = two(d, f)?;
                    Some(format!("{{{vars}, rows := {graph}, {source}}}").into_boxed_str())
                })
            } else {
                declaration(d, f).map(|source| format!("({graph},{source})").into_boxed_str())
            }
        });
    }
    schemes
}

// ScriptArithmetic.Two. Read the two arguments of the actual k. A
// shadowed name or a different return arm cannot certify this shape.
fn two(d: &Driver<'_>, f: &Definition) -> Option<String> {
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
    let name = identifier(&node.first_child()?).ok()?;
    let chain = condition::body(f.body.clone()).ok()?;
    let catch = one(&strip(&chain).ok()?, K::CatchExpression).ok()?;
    let [target, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock]).ok()?;
    let target = strip(&one(&target, K::OperatorChain).ok()?).ok()?;
    let h = d.effects.catalog.inline_handler(&block).ok()??;
    let ([op], [val]) = (h.operations.as_slice(), h.values.as_slice()) else {
        return None;
    };
    let v = identifier(&one(val.pattern.as_ref()?, K::IdentifierPattern).ok()?).ok()?;
    let ret = strip(&condition::body(val.body.clone()).ok()?).ok()?;
    if identifier(&one(&target, K::IdentifierExpression).ok()?).ok()? != name
        || op.arm.guard.is_some()
        || op.arm.pattern.is_some()
        || val.guard.is_some()
        || op.reply != Payload::Scalar(Bound::scalar(Base::Int))
        || v == "_"
        || op.k == "_"
        || identifier(&one(&ret, K::IdentifierExpression).ok()?).ok()? != v
    {
        return None;
    }
    let arm = strip(&condition::body(op.arm.body.clone()).ok()?).ok()?;
    let nodes = arm.children().collect::<Vec<_>>();
    let Group::Binary(Infix::Add, l, r) = condition::parse_in(d.lib, d.link, &nodes, &arm).ok()?
    else {
        return None;
    };
    let reply = |g| {
        let Group::Operand([head, arg]) = g else {
            return None;
        };
        if head.kind() != K::IdentifierExpression
            || identifier(head).ok()? != op.k
            || !matches!(arg.kind(), K::MlArgument | K::CallTail)
        {
            return None;
        }
        let x = strip(&one(arg, K::OperatorChain).ok()?).ok()?;
        tokens(&one(&x, K::IntegerLiteral).ok()?)
            .next()?
            .text()
            .parse::<u64>()
            .ok()
    };
    Some(format!(
        "target := {:?}, left := {}, right := {}",
        op.key,
        reply(*l)?,
        reply(*r)?
    ))
}

fn declaration(d: &Driver<'_>, f: &Definition) -> Option<String> {
    let [
        Param::Pattern {
            node: first,
            computation: a,
            ..
        },
        Param::Pattern {
            node: second,
            computation: b,
            ..
        },
    ] = f.params.as_slice()
    else {
        return None;
    };
    let (action, state) = match (a, b) {
        (true, false) => (first, second),
        (false, true) => (second, first),
        _ => return None,
    };
    let state = identifier(&state.first_child()?).ok()?;
    let action = identifier(&action.first_child()?).ok()?;
    let chain = condition::body(f.body.clone()).ok()?;
    let catch = one(&strip(&chain).ok()?, K::CatchExpression).ok()?;
    let [target, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock]).ok()?;
    let target = strip(&one(&target, K::OperatorChain).ok()?).ok()?;
    if identifier(&one(&target, K::IdentifierExpression).ok()?).ok()? != action {
        return None;
    }
    let h = d.effects.catalog.inline_handler(&block).ok()??;
    let ([op], [val]) = (h.operations.as_slice(), h.values.as_slice()) else {
        return None;
    };
    let v = identifier(&one(val.pattern.as_ref()?, K::IdentifierPattern).ok()?).ok()?;
    if op.arm.guard.is_some()
        || op.arm.pattern.is_some()
        || val.guard.is_some()
        || v == state
        || state == op.k
        || state == "_"
        || action == state
        || op.reply != Payload::Scalar(Bound::scalar(Base::Int))
    {
        return None;
    }
    let env = ArmScope {
        d,
        f,
        state: Some(state),
        action,
        k: &op.k,
        unit_reply: false,
        action_first: *a,
    };
    let value = env.chain(&condition::body(val.body.clone()).ok()?, false)?;
    let arm = env.chain(&condition::body(op.arm.body.clone()).ok()?, true)?;
    Some(format!("⟨{:?},{arm},{value}⟩", op.key))
}

struct ArmScope<'a, 'lib> {
    d: &'a Driver<'lib>,
    f: &'a Definition,
    state: Option<String>,
    action: String,
    k: &'a str,
    unit_reply: bool,
    action_first: bool,
}

impl ArmScope<'_, '_> {
    fn chain(&self, n: &Node, effects: bool) -> Option<String> {
        let ns = strip(n).ok()?.children().collect::<Vec<_>>();
        self.group(
            condition::parse_in(self.d.lib, self.d.link, &ns, n).ok()?,
            effects,
        )
    }

    fn group(&self, g: Group<'_>, effects: bool) -> Option<String> {
        let scalar = |s: String| if effects { format!("(.pure {s})") } else { s };
        match g {
            Group::Binary(op @ (Infix::Add | Infix::Mul), a, b) => {
                let plus = op == Infix::Add;
                let a = self.group(*a, effects && plus)?;
                let b = self.group(*b, effects && plus)?;
                Some(if plus {
                    format!("(.add {a} {b})")
                } else {
                    scalar(format!("(.mul {a} {b})"))
                })
            }
            Group::Operand([n]) => match n.kind() {
                K::IntegerLiteral => {
                    let v = tokens(n).next()?.text().parse::<u64>().ok()?;
                    Some(scalar(format!("(.lit {v})")))
                }
                K::IdentifierExpression if self.state.as_ref() == Some(&identifier(n).ok()?) => {
                    Some(scalar(".state".into()))
                }
                K::ParenthesizedExpression => self.chain(&one(n, K::OperatorChain).ok()?, effects),
                _ => None,
            },
            Group::Operand([head, tail]) if effects => {
                let name = identifier(head).ok()?;
                if name == self.k {
                    return Some(format!("(.bare {})", self.reply(head, tail)?));
                }
                if name == self.action
                    || self.state.as_ref() == Some(&name)
                    || !matches!(tail.kind(), K::CallTail | K::MlArgument)
                {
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
                if self.state.is_none() {
                    let [(None, resume)] = args.items.as_slice() else {
                        return None;
                    };
                    return Some(format!("(.again {} (.lit 0))", self.resumption(resume)?));
                }
                let [(None, first), (None, second)] = args.items.as_slice() else {
                    return None;
                };
                let (resume, state) = if self.action_first {
                    (first, second)
                } else {
                    (second, first)
                };
                Some(format!(
                    "(.again {} {})",
                    self.resumption(resume)?,
                    self.chain(state, false)?
                ))
            }
            Group::Operand([owner, path, arg])
                if effects
                    && path.kind() == K::PathTail
                    && arg.kind() == K::CallTail
                    && arg.first_child().is_none() =>
            {
                let catalog = &self.d.effects.catalog;
                let name = identifier(owner).ok()?;
                let id = catalog
                    .operation(&name, &identifier(path).ok()?, owner)
                    .ok()??;
                let (op, _, reply) = catalog.strict_operation(id, &name, owner)?;
                (reply == Payload::Scalar(Bound::scalar(Base::Int)))
                    .then(|| format!("(.send ({},{}))", op.parent, op.op))
            }
            _ => None,
        }
    }

    fn resumption(&self, resume: &Node) -> Option<String> {
        let ns = strip(resume).ok()?.children().collect::<Vec<_>>();
        let [k, arg] = ns.as_slice() else { return None };
        self.reply(k, arg)
    }

    fn reply(&self, head: &Node, arg: &Node) -> Option<String> {
        if head.kind() != K::IdentifierExpression
            || identifier(head).ok()? != self.k
            || !matches!(arg.kind(), K::MlArgument | K::CallTail)
        {
            return None;
        }
        if self.unit_reply {
            // This fragment uses 0 for the unique unit reply. Accept
            // only an actual empty argument list on the continuation.
            return (arg.kind() == K::CallTail && arg.first_child().is_none())
                .then(|| "(.lit 0)".into());
        }
        self.chain(&one(arg, K::OperatorChain).ok()?, false)
    }
}
