//! Test projection for ScriptGuardSyntax. Read the declaration called
//! by the actual producer. Only a single unit -> bool operation and a
//! single observed channel can be represented by this signature.
use super::*;
use exchange::argument;
use selection::{binder, reference};

pub(super) fn read(d: &Driver<'_>, work: &Definition) -> Option<GuardSyntax> {
    if !matches!(work.params.as_slice(), [Param::Unit]) || work.result.is_some() {
        return None;
    }
    let [head, arg] = expression(&work.body)?
        .children()
        .collect::<Vec<_>>()
        .try_into()
        .ok()?;
    let f = resolve(d, work, &head)?;
    if f.result.is_some() || f.local_loop.is_some() {
        return None;
    }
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
    let action = binder(node)?;
    let ty = one(&node.last_child()?, K::TypeExpression).ok()?;
    let catalog = &d.effects.catalog;
    let Permission::Only(allowed) = catalog.permission(&annotation(&ty)?).ok()? else {
        return None;
    };
    let catch = one(&expression(&f.body)?, K::CatchExpression).ok()?;
    let [target, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock]).ok()?;
    let h = catalog.inline_handler(&block).ok()??;
    let pick = h.operations.first()?.key;
    if allowed != [pick.0]
        || !h.values.is_empty()
        || reference(&one(&target, K::OperatorChain).ok()?)? != action
    {
        return None;
    }
    let mut scope = Scope {
        d,
        pick,
        ask: None,
        bound: vec![action],
    };
    let mut clauses = Vec::new();
    for op in h.operations {
        if op.key != pick
            || op.arm.pattern.is_some()
            || op.payload != Payload::Scalar(Bound::UNIT)
            || op.reply != Payload::Scalar(Bound::scalar(Base::Bool))
            || op.k == "_"
            || scope.bound.contains(&op.k)
        {
            return None;
        }
        scope.bound.push(op.k.clone());
        let guard = if let Some(g) = op.arm.guard {
            format!("some ({})", scope.guard(f, &op.k, &expression(&g)?)?)
        } else {
            "none".into()
        };
        let body = scope.body(f, &op.k, &expression(&op.arm.body)?)?;
        clauses.push(format!("({guard},{body})"));
        scope.bound.pop();
    }
    scope.bound.clear();
    let ops = scope.action(work, &argument(&arg)?)?;
    Some(GuardSyntax {
        pick,
        ask: scope.ask?,
        clauses: clauses.join(","),
        ops,
    })
}

fn expression(body: &Node) -> Option<Node> {
    strip(&condition::body(body.clone()).ok()?).ok()
}

fn resolve<'a>(d: &'a Driver<'_>, f: &Definition, head: &Node) -> Option<&'a Definition> {
    if head.kind() != K::IdentifierExpression {
        return None;
    }
    Some(
        d.dependency(f, &tokens(head).next()?)?
            .row_definition()?
            .as_ref(),
    )
}

fn block(expr: &Node) -> Option<Vec<Node>> {
    let b = one(expr, K::BracedStatementBlockExpression).ok()?;
    if record_literal(&b) {
        return None;
    }
    b.children()
        .filter(|s| s.kind() != K::BlockStatementSeparator)
        .map(|s| (s.kind() == K::Statement).then(|| single(&s).ok())?)
        .collect()
}

fn call(ns: &[Node], k: &str, bit: &str) -> Option<()> {
    let [head, arg] = ns else { return None };
    (head.kind() == K::IdentifierExpression
        && identifier(head).ok()? == k
        && reference(&argument(arg)?)? == bit)
        .then_some(())
}

struct Scope<'a, 'lib> {
    d: &'a Driver<'lib>,
    pick: Key,
    ask: Option<Key>,
    bound: Vec<String>,
}

impl Scope<'_, '_> {
    fn guard(&mut self, f: &Definition, k: &str, expr: &Node) -> Option<String> {
        if let Some(name) = reference(expr) {
            return matches!(name.as_str(), "true" | "false").then(|| format!(".bit {name}"));
        }
        if let Some(end) = self.read_then(f, expr) {
            return (reference(&end)? == "false").then(|| ".read".into());
        }
        let ns = expr.children().collect::<Vec<_>>();
        let Group::Binary(Infix::Eq, l, r) =
            condition::parse_in(self.d.lib, self.d.link, &ns, expr).ok()?
        else {
            return None;
        };
        let (Group::Operand(lhs), Group::Operand([n])) = (*l, *r) else {
            return None;
        };
        call(lhs, k, "false")?;
        if n.kind() != K::IntegerLiteral {
            return None;
        }
        let n = tokens(n).next()?.text().parse::<u64>().ok()?;
        Some(format!(".resume {n}"))
    }

    fn body(&mut self, f: &Definition, k: &str, expr: &Node) -> Option<&'static str> {
        if self.d.lib.integer(expr).is_ok_and(|n| n == 4.into()) {
            return Some(".stop");
        }
        let after = self.read_then(f, expr);
        let ns = after
            .as_ref()
            .unwrap_or(expr)
            .children()
            .collect::<Vec<_>>();
        call(&ns, k, "true")?;
        Some(if after.is_some() { ".read" } else { ".call" })
    }

    fn read_then(&mut self, f: &Definition, expr: &Node) -> Option<Node> {
        let [read, end] = block(expr)?.try_into().ok()?;
        self.say(f, &read)?;
        strip(&end).ok()
    }

    fn action(&mut self, work: &Definition, expr: &Node) -> Option<String> {
        let mut terms = block(expr)?;
        if self.d.lib.integer(&terms.pop()?).ok()? != 1.into() {
            return None;
        }
        let mut ops = Vec::new();
        for t in terms {
            if t.kind() == K::BindingStatement {
                let [header, body] = children(&t, [K::BindingHeader, K::BindingBody]).ok()?;
                let pattern = one(&header, K::Pattern).ok()?;
                let name = identifier(&one(&pattern, K::IdentifierPattern).ok()?).ok()?;
                let (key, reply) = self.operation(&one(&body, K::OperatorChain).ok()?)?;
                if key != self.pick
                    || reply != Payload::Scalar(Bound::scalar(Base::Bool))
                    || matches!(name.as_str(), "true" | "false")
                {
                    return None;
                }
                self.bound.push(name);
                ops.push(".pick");
            } else {
                self.say(work, &t)?;
                ops.push(".ask");
            }
        }
        Some(ops.join(","))
    }

    fn say(&mut self, f: &Definition, expr: &Node) -> Option<()> {
        let [head, arg] = strip(expr)
            .ok()?
            .children()
            .collect::<Vec<_>>()
            .try_into()
            .ok()?;
        let name = identifier(&head).ok()?;
        let target = resolve(self.d, f, &head)?;
        let printer = self
            .d
            .bundled
            .console_value("say", &target.body)?
            .row_definition()?;
        if self.bound.contains(&name) || !std::ptr::eq(printer.as_ref(), target) {
            return None;
        }
        let (key, reply) = self.operation(&argument(&arg)?)?;
        if key.0 == self.pick.0
            || reply != Payload::Parameter(0)
            || self.ask.is_some_and(|a| a != key)
        {
            return None;
        }
        self.ask = Some(key);
        Some(())
    }

    fn operation(&self, expr: &Node) -> Option<(Key, Payload)> {
        let [head, path, tail] = strip(expr)
            .ok()?
            .children()
            .collect::<Vec<_>>()
            .try_into()
            .ok()?;
        if head.kind() != K::IdentifierExpression
            || path.kind() != K::PathTail
            || !sequence::unit_arg(&tail)
        {
            return None;
        }
        let name = identifier(&head).ok()?;
        if self.bound.contains(&name) {
            return None;
        }
        let catalog = &self.d.effects.catalog;
        let id = catalog
            .operation(&name, &identifier(&path).ok()?, &head)
            .ok()??;
        let (op, payload, reply) = catalog.strict_operation(id, &name, &head)?;
        (payload == Payload::Scalar(Bound::UNIT)).then_some(((op.parent, op.op), reply))
    }
}
