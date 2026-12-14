//! Project a direct h (k (p::op())) and a second integer arm. Keep
//! the requested and handled keys separate for the kernel to compare.
use super::*;

pub(super) fn read(d: &Driver<'_>, f: &Definition, graph: &str) -> Option<Box<str>> {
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
    let catalog = &d.effects.catalog;
    let Permission::Only(allowed) = catalog.permission(&annotation(&ty)?).ok()? else {
        return None;
    };
    let chain = condition::body(f.body.clone()).ok()?;
    let catch = one(&strip(&chain).ok()?, K::CatchExpression).ok()?;
    let [target, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock]).ok()?;
    let h = catalog.inline_handler(&block).ok()??;
    let [first, second] = h.operations.as_slice() else {
        return None;
    };
    if !h.values.is_empty()
        || selection::reference(&one(&target, K::OperatorChain).ok()?)? != action
        || h.operations.iter().any(|op| {
            op.arm.guard.is_some()
                || op.arm.pattern.is_some()
                || op.payload != Payload::Scalar(Bound::UNIT)
                || op.reply != Payload::Scalar(Bound::scalar(Base::Int))
                || op.k == action
        })
        || first.k == "_"
    {
        return None;
    }
    let (head, outer) = call(&condition::body(first.arm.body.clone()).ok()?)?;
    let name = identifier(&head).ok()?;
    if name == first.k
        || name == action
        || !std::ptr::eq(
            f,
            d.dependency(f, &tokens(&head).next()?)?
                .row_definition()?
                .as_ref(),
        )
    {
        return None;
    }
    let (k, inner) = call(&outer)?;
    if identifier(&k).ok()? != first.k {
        return None;
    }
    let nodes = strip(&inner).ok()?.children().collect::<Vec<_>>();
    let [owner, path, arg] = nodes.as_slice() else {
        return None;
    };
    if path.kind() != K::PathTail || arg.kind() != K::CallTail || arg.first_child().is_some() {
        return None;
    }
    let family = identifier(owner).ok()?;
    let id = catalog
        .operation(&family, &identifier(path).ok()?, owner)
        .ok()??;
    let (request, payload, reply) = catalog.strict_operation(id, &family, owner)?;
    if payload != Payload::Scalar(Bound::UNIT) || reply != Payload::Scalar(Bound::scalar(Base::Int))
    {
        return None;
    }
    let scope = ArmScope {
        d,
        f,
        action,
        state: None,
        k: &second.k,
        unit_reply: false,
        action_first: true,
    };
    let body = scope.chain(&condition::body(second.arm.body.clone()).ok()?, true)?;
    Some(
        format!(
            "⟨{graph},{allowed:?},{:?},{:?},{:?},{body}⟩",
            first.key,
            (request.parent, request.op),
            second.key
        )
        .into_boxed_str(),
    )
}

pub(super) fn call(expr: &Node) -> Option<(Node, Node)> {
    let nodes = strip(expr).ok()?.children().collect::<Vec<_>>();
    let [head, tail] = nodes.as_slice() else {
        return None;
    };
    if head.kind() != K::IdentifierExpression || !matches!(tail.kind(), K::MlArgument | K::CallTail)
    {
        return None;
    }
    let args = apply::Arguments::read(tail).ok()?;
    let [(None, arg)] = args.items.as_slice() else {
        return None;
    };
    Some((head.clone(), arg.clone()))
}
