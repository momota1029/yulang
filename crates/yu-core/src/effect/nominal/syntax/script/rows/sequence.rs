//! Independent syntax projection for Fresh.ScriptSequence. Keep declaration
//! identity, not just the spelling of a continuation, operation or printer.
use super::*;
use crate::effect::nominal::syntax::{branch::condition, children, expressions::strip, value_name};

#[derive(Debug, PartialEq)]
pub(super) enum Event {
    Send(Key, Option<String>),
    Resume(bool),
}

#[derive(Debug)]
pub(super) enum Source {
    Action(Vec<Event>),
    Handler {
        graph: Box<str>,
        callback: bool,
        allowed: Vec<u64>,
        target: Key,
        arm: Vec<Event>,
        writer: usize,
        keys: Vec<Key>,
    },
}

pub(super) fn read(d: &Driver<'_>, f: &Definition, graph: Option<&str>) -> Option<Source> {
    if graph.is_none() && !matches!(f.params.as_slice(), [Param::Unit]) {
        return None;
    }
    let (writer, keys) = d.effects.catalog.sequence_keys()?;
    let mut scope = Scope {
        d,
        f,
        out: keys[writer],
        param: "",
        k: None,
    };
    if matches!(f.params.as_slice(), [Param::Unit]) {
        return scope.block(&f.body).map(Source::Action);
    }
    let graph = graph?;
    let body = condition::body(f.body.clone()).ok()?;
    let [
        Param::Pattern {
            node, computation, ..
        },
    ] = f.params.as_slice()
    else {
        return None;
    };
    let name = identifier(&node.first_child()?).ok()?;
    scope.param = &name;
    let permission = match node.children().nth(1) {
        Some(ann) => {
            let ty = one(&ann, K::TypeExpression).ok()?;
            if *computation {
                d.effects.catalog.permission(&annotation(&ty)?).ok()?
            } else {
                d.open_callback(&ty, ty.last_child()?)
                    .ok()?
                    .grant
                    .permission
            }
        }
        None => Permission::Hidden,
    };
    let allowed = match permission {
        Permission::Only(ps) => ps,
        Permission::Hidden => vec![],
        Permission::Glob => return None,
    };
    let catch = one(&strip(&body).ok()?, K::CatchExpression).ok()?;
    let [expr, arms] = children(&catch, [K::CatchScrutinee, K::CatchBlock]).ok()?;
    let chain = strip(&one(&expr, K::OperatorChain).ok()?).ok()?;
    let mut nodes = chain.children();
    let head = nodes.next()?;
    if !value_name(&head)
        || identifier(&head).ok()? != name
        || (!computation && !unit_arg(&nodes.next()?))
        || nodes.next().is_some()
    {
        return None;
    }
    let handler = d.effects.catalog.inline_handler(&arms).ok()??;
    let ([op], []) = (handler.operations.as_slice(), handler.values.as_slice()) else {
        return None;
    };
    if op.arm.guard.is_some() || op.reply != Payload::Scalar(Bound::UNIT) || op.k == name {
        return None;
    }
    match &op.arm.pattern {
        None if op.payload == Payload::Scalar(Bound::UNIT) => (),
        Some(p) if op.key == scope.out => {
            // Only an irrefutable, unused binder. Do not let a shadowed
            // printer or a pattern test enter this straight-line model.
            let id = one(p, K::IdentifierPattern).ok()?;
            let name = identifier(&id).ok()?;
            if tokens(&id).count() != 1
                || matches!(name.as_str(), "true" | "false")
                || op
                    .arm
                    .body
                    .descendants()
                    .any(|n| value_name(&n) && identifier(&n).ok().as_deref() == Some(&name))
            {
                return None;
            }
        }
        _ => return None,
    }
    scope.k = Some(&op.k);
    let arm = scope.block(&op.arm.body)?;
    Some(Source::Handler {
        graph: graph.into(),
        callback: !*computation,
        allowed,
        target: op.key,
        arm,
        writer,
        keys,
    })
}

fn unit(n: &Node) -> bool {
    one(n, K::ParenthesizedExpression).is_ok_and(|p| p.first_child().is_none())
}

pub(super) fn unit_arg(tail: &Node) -> bool {
    (tail.kind() == K::CallTail && tail.first_child().is_none())
        || (tail.kind() == K::MlArgument && one(tail, K::OperatorChain).is_ok_and(|n| unit(&n)))
}

struct Scope<'a, 'lib> {
    d: &'a Driver<'lib>,
    f: &'a Definition,
    out: Key,
    param: &'a str,
    k: Option<&'a str>,
}

impl Scope<'_, '_> {
    fn block(&self, body: &Node) -> Option<Vec<Event>> {
        let block = if body.kind() == K::OperatorChain {
            if unit(body) {
                return Some(vec![]);
            }
            let chain = strip(body).ok()?;
            let Ok(block) = one(&chain, K::BracedStatementBlockExpression) else {
                return Some(vec![self.command(&chain)?]);
            };
            block
        } else {
            body.clone()
        };
        if !matches!(
            block.kind(),
            K::BracedStatementBlockExpression | K::IndentedStatementBlock
        ) || record_literal(&block)
        {
            return None;
        }
        block
            .children()
            .filter(|s| s.kind() != K::BlockStatementSeparator)
            .map(|s| self.command(&one(&s, K::OperatorChain).ok()?))
            .collect()
    }

    fn command(&self, chain: &Node) -> Option<Event> {
        let ns: Vec<_> = strip(chain).ok()?.children().collect();
        let head = ns.first().filter(|h| value_name(h))?;
        let name = identifier(head).ok()?;
        if name == self.param {
            return None;
        }
        if let [_, path, tail] = ns.as_slice() {
            if path.kind() != K::PathTail || !unit_arg(tail) {
                return None;
            }
            let catalog = &self.d.effects.catalog;
            let id = catalog
                .operation(&name, &identifier(path).ok()?, head)
                .ok()??;
            let (op, payload, reply) = catalog.strict_operation(id, &name, head)?;
            return (payload == Payload::Scalar(Bound::UNIT)
                && reply == Payload::Scalar(Bound::UNIT))
            .then_some(Event::Send((op.parent, op.op), None));
        }
        let [_, tail] = ns.as_slice() else {
            return None;
        };
        if self.k == Some(&name) {
            return unit_arg(tail).then_some(Event::Resume(false));
        }
        if !matches!(tail.kind(), K::MlArgument | K::CallTail) {
            return None;
        }
        let target = self
            .d
            .dependency(self.f, &tokens(head).next()?)?
            .row_definition()?;
        let arg = strip(&one(tail, K::OperatorChain).ok()?).ok()?;
        if std::ptr::eq(self.f, target.as_ref()) {
            let [k, reply] = arg.children().collect::<Vec<_>>().try_into().ok()?;
            return (value_name(&k) && identifier(&k).ok()? == self.k? && unit_arg(&reply))
                .then_some(Event::Resume(true));
        }
        if !self.d.bundled.in_console(&target.body) {
            return None;
        }
        let text = match name.as_str() {
            "say" => format!("{}\n", self.d.lib.integer(&arg).ok()?),
            "print" | "println" => {
                let s = one(&arg, K::StringLiteral).ok()?;
                if s.first_child().is_some() {
                    return None;
                }
                let text = s.to_string();
                let literal = text.trim().strip_prefix('"')?.strip_suffix('"')?;
                format!("{literal}{}", if name == "print" { "" } else { "\n" })
            }
            _ => return None,
        };
        Some(Event::Send(self.out, Some(text)))
    }
}
