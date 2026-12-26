//! Project a reinstated state handler and its client into
//! ScriptFamilyHandler. Resolve every call in its declaration's scope.
//! Unrecognized bodies cannot produce a certificate.
use super::*;
use exchange::argument;
use selection::{binder, reference};

fn body(f: &Definition) -> Option<Node> {
    strip(&condition::body(f.body.clone()).ok()?).ok()
}

fn parameter(p: &Param, action: bool) -> Option<String> {
    let Param::Pattern {
        node, computation, ..
    } = p
    else {
        return None;
    };
    (*computation == action).then(|| binder(node))?
}

fn callee<'a>(
    d: &'a Driver<'_>,
    f: &Definition,
    head: &Node,
    bound: &[&str],
) -> Option<&'a Definition> {
    if head.kind() != K::IdentifierExpression || bound.contains(&identifier(head).ok()?.as_str()) {
        return None;
    }
    Some(
        d.dependency(f, &tokens(head).next()?)?
            .row_definition()?
            .as_ref(),
    )
}

pub(super) fn read(d: &Driver<'_>, f: &Definition, graph: &str) -> Option<Box<str>> {
    let [s, x] = f.params.as_slice() else {
        return None;
    };
    let s = parameter(s, false)?;
    let x = parameter(x, false)?;
    let [h, first, second] = body(f)?.children().collect::<Vec<_>>().try_into().ok()?;
    if s == x || reference(&argument(&first)?)? != s {
        return None;
    }
    let h = callee(d, f, &h, &[&s, &x])?;
    let [work, value] = argument(&second)?
        .children()
        .collect::<Vec<_>>()
        .try_into()
        .ok()?;
    if reference(&argument(&value)?)? != x {
        return None;
    }
    let work = callee(d, f, &work, &[&s, &x])?;
    let (put, get, shots) = handler(d, h)?;
    let n = client(d, work, put, get, shots.len() > 1)?;
    Some(format!("({graph},{shots:?},{n})").into())
}

fn handler(d: &Driver<'_>, f: &Definition) -> Option<(Key, Key, Vec<bool>)> {
    let [s, a] = f.params.as_slice() else {
        return None;
    };
    let state = parameter(s, false)?;
    let action = parameter(a, true)?;
    let catch = one(&body(f)?, K::CatchExpression).ok()?;
    let [target, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock]).ok()?;
    let h = d.effects.catalog.inline_handler(&block).ok()??;
    let ([put, get], []) = (h.operations.as_slice(), h.values.as_slice()) else {
        return None;
    };
    let payload = binder(put.arm.pattern.as_ref()?)?;
    if state == action
        || [state.as_str(), action.as_str()].contains(&payload.as_str())
        || reference(&one(&target, K::OperatorChain).ok()?)? != action
        || put.key.0 != get.key.0
        || put.key == get.key
        || put.payload != Payload::Parameter(0)
        || get.reply != put.payload
        || put.reply != Payload::Scalar(Bound::UNIT)
        || get.payload != put.reply
        || get.arm.pattern.is_some()
        || put.k == payload
    {
        return None;
    }
    let mut shots = Vec::new();
    for (op, writing) in [(put, true), (get, false)] {
        if op.arm.guard.is_some() || op.k == "_" || op.k == action || op.k == state {
            return None;
        }
        let expr = strip(&condition::body(op.arm.body.clone()).ok()?).ok()?;
        let nodes = expr.children().collect::<Vec<_>>();
        let mut pending = vec![condition::parse_in(d.lib, d.link, &nodes, &expr).ok()?];
        while let Some(group) = pending.pop() {
            let Group::Operand([head, s, k]) = group else {
                let Group::Binary(Infix::Add, l, r) = group else {
                    return None;
                };
                if !writing {
                    return None;
                }
                pending.extend([*r, *l]);
                continue;
            };
            let new = reference(&argument(s)?)?;
            let [resume, arg] = argument(k)?
                .children()
                .collect::<Vec<_>>()
                .try_into()
                .ok()?;
            let peer = callee(d, f, head, &[&state, &action, &payload, &op.k])?;
            if !std::ptr::eq(f, peer)
                || resume.kind() != K::IdentifierExpression
                || identifier(&resume).ok()? != op.k
            {
                return None;
            }
            if writing {
                if !unit(&arg) || (new != state && new != payload) {
                    return None;
                }
                shots.push(new == payload);
            } else if new != state || reference(&argument(&arg)?)? != state {
                return None;
            }
        }
    }
    Some((put.key, get.key, shots))
}

fn unit(t: &Node) -> bool {
    t.kind() == K::CallTail && t.first_child().is_none()
}

fn client(d: &Driver<'_>, f: &Definition, put: Key, get: Key, list: bool) -> Option<usize> {
    let [x] = f.params.as_slice() else {
        return None;
    };
    let x = parameter(x, false)?;
    let block = one(&body(f)?, K::BracedStatementBlockExpression).ok()?;
    let terms = block
        .children()
        .filter(|s| s.kind() != K::BlockStatementSeparator)
        .collect::<Vec<_>>();
    let n = terms.len().checked_sub(1)?;
    for (i, t) in terms.iter().enumerate() {
        let mut term = strip(&one(t, K::OperatorChain).ok()?).ok()?;
        if i == n && list {
            term = one(&one(&term, K::ListExpression).ok()?, K::OperatorChain).ok()?;
        }
        let [head, arg] = term.children().collect::<Vec<_>>().try_into().ok()?;
        let wrapper = callee(d, f, &head, &[&x])?;
        let [owner, path, tail] = body(wrapper)?
            .children()
            .collect::<Vec<_>>()
            .try_into()
            .ok()?;
        if owner.kind() != K::IdentifierExpression || path.kind() != K::PathTail {
            return None;
        }
        let name = identifier(&owner).ok()?;
        let catalog = &d.effects.catalog;
        let id = catalog
            .operation(&name, &identifier(&path).ok()?, &owner)
            .ok()??;
        let (op, _, _) = catalog.strict_operation(id, &name, &owner)?;
        if i == n {
            if (op.parent, op.op) != get
                || !matches!(wrapper.params.as_slice(), [Param::Unit])
                || !unit(&arg)
                || !unit(&tail)
            {
                return None;
            }
        } else {
            let [p] = wrapper.params.as_slice() else {
                return None;
            };
            let y = parameter(p, false)?;
            if (op.parent, op.op) != put
                || reference(&argument(&arg)?)? != x
                || y == name
                || reference(&argument(&tail)?)? != y
            {
                return None;
            }
        }
    }
    Some(n)
}
