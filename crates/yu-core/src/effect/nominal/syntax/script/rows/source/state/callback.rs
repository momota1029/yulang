//! Read the two direct reinstallation calls independently of the row
//! graph. The first can wrap its previous callback with a payload addition.
use super::*;

pub(super) fn read(
    d: &Driver<'_>,
    f: &Definition,
    r: &CallbackState,
    fresh: bool,
) -> Option<String> {
    let [first, second] = f.params.as_slice() else {
        return None;
    };
    let (cb, arg) = if r.callback_first {
        (first, second)
    } else {
        (second, first)
    };
    let Param::Pattern {
        node: cb,
        computation: false,
        ..
    } = cb
    else {
        return None;
    };
    let Param::Pattern {
        node: arg,
        computation: true,
        ..
    } = arg
    else {
        return None;
    };
    let callback = selection::binder(cb)?;
    let action = selection::binder(arg)?;
    let mask = if let Some(ann) = cb.children().nth(1) {
        let ty = one(&ann, K::TypeExpression).ok()?;
        let arrow = ty.last_child().filter(|n| n.kind() == K::TypeArrowTail)?;
        d.open_callback(&ty, arrow).ok()?.grant.permission
    } else {
        Permission::Hidden
    };
    let ty = one(&arg.last_child()?, K::TypeExpression).ok()?;
    let catalog = &d.effects.catalog;
    let grant = catalog.permission(&annotation(&ty)?).ok()?;
    if mask != r.callback || grant != r.action || callback == action {
        return None;
    }
    let chain = condition::body(f.body.clone()).ok()?;
    let catch = one(&strip(&chain).ok()?, K::CatchExpression).ok()?;
    let [target, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock]).ok()?;
    let h = catalog.inline_handler(&block).ok()??;
    let [trigger, answer] = h.operations.as_slice() else {
        return None;
    };
    let payload = if fresh {
        let name = selection::binder(trigger.arm.pattern.as_ref()?)?;
        if name == action
            || name == callback
            || name == trigger.k
            || trigger.payload != Payload::Scalar(Bound::scalar(Base::Int))
        {
            return None;
        }
        Some(name)
    } else {
        if !unit(trigger) {
            return None;
        }
        None
    };
    if !unit(answer)
        || !h.values.is_empty()
        || selection::reference(&one(&target, K::OperatorChain).ok()?)? != action
        || h.operations.iter().any(|op| {
            op.arm.guard.is_some()
                || op.reply != Payload::Scalar(Bound::scalar(Base::Int))
                || op.k == "_"
                || op.k == action
                || op.k == callback
        })
    {
        return None;
    }
    let resume = |op: &Clause, payload: Option<&str>| {
        let body = condition::body(op.arm.body.clone()).ok()?;
        let parts = strip(&body).ok()?.children().collect::<Vec<_>>();
        let [head, tail] = parts.as_slice() else {
            return None;
        };
        let name = identifier(head).ok()?;
        if head.kind() != K::IdentifierExpression
            || tail.kind() != K::CallTail
            || [action.as_str(), callback.as_str(), op.k.as_str()].contains(&name.as_str())
            || payload == Some(name.as_str())
            || !std::ptr::eq(
                f,
                d.dependency(f, &tokens(head).next()?)?
                    .row_definition()?
                    .as_ref(),
            )
        {
            return None;
        }
        let args = apply::Arguments::read(tail).ok()?;
        let [(None, a), (None, b)] = args.items.as_slice() else {
            return None;
        };
        let (kept, call) = if r.callback_first { (a, b) } else { (b, a) };
        if let Some(x) = payload {
            addition(d, kept, &callback, x)?;
        } else if selection::reference(kept)? != callback {
            return None;
        }
        let (k, value) = reply::call(call)?;
        (identifier(&k).ok()? == op.k).then_some(value)
    };
    let call = strip(&resume(trigger, payload.as_deref())?)
        .ok()?
        .children()
        .collect::<Vec<_>>();
    let [head, tail] = call.as_slice() else {
        return None;
    };
    if head.kind() != K::IdentifierExpression
        || identifier(head).ok()? != callback
        || !sequence::unit_arg(tail)
    {
        return None;
    }
    let value = one(&strip(&resume(answer, None)?).ok()?, K::IntegerLiteral).ok()?;
    let n = tokens(&value).next()?.text().parse::<u64>().ok()?;
    Some(format!(
        "⟨{},{},{:?},{:?},{n}⟩",
        permission(&mask),
        permission(&grant),
        trigger.key,
        answer.key
    ))
}

fn unit(op: &Clause) -> bool {
    op.arm.pattern.is_none() && op.payload == Payload::Scalar(Bound::UNIT)
}

fn addition(d: &Driver<'_>, arg: &Node, callback: &str, payload: &str) -> Option<()> {
    let lambda = one(&strip(arg).ok()?, K::LambdaExpression).ok()?;
    let mut parameters = lambda::parameters(&lambda);
    if !matches!(parameters.next()?, lambda::Parameter::Name(t) if t.text() == "_")
        || parameters.next().is_some()
    {
        return None;
    }
    let body = strip(&single(&lambda).ok()?).ok()?;
    let nodes: Vec<_> = body.children().collect();
    let Group::Binary(Infix::Add, left, right) =
        condition::parse_in(d.lib, d.link, &nodes, &body).ok()?
    else {
        return None;
    };
    let (Group::Operand([head, call]), Group::Operand([value])) = (*left, *right) else {
        return None;
    };
    (head.kind() == K::IdentifierExpression
        && identifier(head).ok()? == callback
        && sequence::unit_arg(call)
        && value.kind() == K::IdentifierExpression
        && identifier(value).ok()? == payload)
        .then_some(())
}

fn permission(p: &Permission) -> String {
    match p {
        Permission::Hidden => ".hidden".into(),
        Permission::Glob => ".glob".into(),
        Permission::Only(ids) => format!(".only {ids:?}"),
    }
}
