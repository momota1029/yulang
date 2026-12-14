//! Select resolved declarations, in source order, independently of
//! the projection's allocation order. Never treat a peer as a reinstall.
use super::*;

pub(super) fn attach(d: &Driver<'_>, f: &Definition, graph: &str) -> Option<Box<str>> {
    let [
        Param::Pattern {
            node,
            computation: false,
            ..
        },
    ] = f.params.as_slice()
    else {
        return None;
    };
    let name = selector(node)?;
    let chain = condition::body(f.body.clone()).ok()?;
    let choice = one(&strip(&chain).ok()?, K::IfExpression).ok()?;
    let (mut arms, fallback) = control::branches(&choice, |test, body| Ok((test, body))).ok()?;
    let (test, body) = arms.next()?;
    if arms.next().is_some() || reference(&test)? != name {
        return None;
    }
    let read = |node: Node| {
        let chain = condition::body(node).ok()?;
        let head = one(&strip(&chain).ok()?, K::IdentifierExpression).ok()?;
        if identifier(&head).ok()? == name {
            return None;
        }
        let target = d.dependency(f, &tokens(&head).next()?)?.row_definition()?;
        declaration(d, target)
    };
    let yes = read(body)?;
    let no = read(fallback?)?;
    Some(format!("⟨{graph},{yes},{no}⟩").into_boxed_str())
}

// The observer supplies this field explicitly. Accept only a single
// unrenamed selector with a literal, effect-free Boolean default.
fn selector(node: &Node) -> Option<String> {
    if let Some(name) = binder(node) {
        return Some(name);
    }
    let record = one(node, K::RecordPattern).ok()?;
    let field = one(&record, K::RecordPatternField).ok()?;
    let default = one(&field, K::OperatorChain).ok()?;
    if !matches!(reference(&default)?.as_str(), "true" | "false") {
        return None;
    }
    let name = identifier(&field).ok()?;
    (name != "_").then_some(name)
}

pub(super) fn binder(node: &Node) -> Option<String> {
    let id = node
        .first_child()
        .filter(|p| p.kind() == K::IdentifierPattern)?;
    let name = identifier(&id).ok()?;
    (name != "_" && tokens(&id).count() == 1).then_some(name)
}

pub(super) fn reference(node: &Node) -> Option<String> {
    identifier(&one(&strip(node).ok()?, K::IdentifierExpression).ok()?).ok()
}

fn declaration(d: &Driver<'_>, f: &Definition) -> Option<String> {
    let [
        Param::Pattern {
            node, computation, ..
        },
    ] = f.params.as_slice()
    else {
        return None;
    };
    let action = binder(node)?;
    let chain = condition::body(f.body.clone()).ok()?;
    if !computation {
        // Selected.identity proves the empty table is the strict identity.
        return (reference(&chain)? == action).then(|| "⟨[],[]⟩".into());
    }
    let ty = one(&node.last_child()?, K::TypeExpression).ok()?;
    let Permission::Only(allowed) = d.effects.catalog.permission(&annotation(&ty)?).ok()? else {
        return None;
    };
    let catch = one(&strip(&chain).ok()?, K::CatchExpression).ok()?;
    let [target, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock]).ok()?;
    let h = d.effects.catalog.inline_handler(&block).ok()??;
    if reference(&one(&target, K::OperatorChain).ok()?)? != action || !h.values.is_empty() {
        return None;
    }
    let mut arms = Vec::new();
    for op in &h.operations {
        if op.arm.guard.is_some() || op.k == action {
            return None;
        }
        // The model never inspects the payload. A wildcard accepts
        // every string without introducing a binding in the arm.
        let unit_reply = op.reply == Payload::Scalar(Bound::UNIT);
        if unit_reply {
            let pat = one(op.arm.pattern.as_ref()?, K::IdentifierPattern).ok()?;
            if tokens(&pat).next()?.text() != "_"
                || op.payload != Payload::Scalar(Bound::scalar(Base::Str))
            {
                return None;
            }
        } else if op.arm.pattern.is_some()
            || op.payload != Payload::Scalar(Bound::UNIT)
            || op.reply != Payload::Scalar(Bound::scalar(Base::Int))
        {
            return None;
        }
        let scope = ArmScope {
            d,
            f,
            action: action.clone(),
            state: None,
            k: &op.k,
            unit_reply,
            action_first: true,
        };
        let code = scope.chain(&condition::body(op.arm.body.clone()).ok()?, true)?;
        arms.push(format!("({:?},{code})", op.key));
    }
    Some(format!("⟨{allowed:?},[{}]⟩", arms.join(",")))
}
