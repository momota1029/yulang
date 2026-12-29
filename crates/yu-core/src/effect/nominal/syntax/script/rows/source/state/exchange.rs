//! Independent source projection for ScriptListExchange. The only
//! values entering Lean are resolved keys, permissions and naturals.
use super::*;

pub(super) fn read(
    d: &Driver<'_>,
    f: &Definition,
    graph: &str,
    local: Option<&str>,
) -> Option<Box<str>> {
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
    let int = Bound::scalar(Base::Int);
    let catalog = &d.effects.catalog;
    let Permission::Only(allowed) = catalog.permission(&annotation(&ty)?).ok()? else {
        return None;
    };
    let chain = condition::body(f.body.clone()).ok()?;
    let catch = one(&strip(&chain).ok()?, K::CatchExpression).ok()?;
    let [target, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock]).ok()?;
    let handler = catalog.inline_handler(&block).ok()??;
    let ([op], []) = (handler.operations.as_slice(), handler.values.as_slice()) else {
        return None;
    };
    let xs = selection::binder(op.arm.pattern.as_ref()?)?;
    if list_item(d, &ty)? != int
        || selection::reference(&one(&target, K::OperatorChain).ok()?)? != action
        || op.arm.guard.is_some()
        || op.k == "_"
        || op.k == action
        || xs == action
        || xs == op.k
        || op.payload != op.reply
        || if local.is_some() {
            !matches!(op.payload, Payload::Local(_))
        } else {
            op.payload != Payload::List(int)
        }
    {
        return None;
    }
    let mut scope = Scope {
        d,
        f,
        action,
        xs,
        k: &op.k,
        local: local.is_some(),
        body: Vec::new(),
    };
    let arm = strip(&condition::body(op.arm.body.clone()).ok()?).ok()?;
    let last = if let Ok(block) = one(&arm, K::BracedStatementBlockExpression) {
        let mut commands = block
            .children()
            .filter(|s| s.kind() != K::BlockStatementSeparator)
            .collect::<Vec<_>>();
        let last = commands.pop()?;
        for command in commands {
            scope.send(&one(&command, K::OperatorChain).ok()?)?;
        }
        strip(&one(&last, K::OperatorChain).ok()?).ok()?
    } else {
        arm
    };
    let nodes = last.children().collect::<Vec<_>>();
    scope.shots(condition::parse_in(d.lib, d.link, &nodes, &last).ok()?)?;
    let ports = local.map(|s| format!("{s},")).unwrap_or_default();
    Some(
        format!(
            "⟨{ports}{graph},{:?},{allowed:?},[{}]⟩",
            op.key,
            scope.body.join(",")
        )
        .into_boxed_str(),
    )
}

struct Scope<'a, 'lib> {
    d: &'a Driver<'lib>,
    f: &'a Definition,
    action: String,
    xs: String,
    k: &'a str,
    local: bool,
    body: Vec<String>,
}

pub(super) fn argument(tail: &Node) -> Option<Node> {
    if !matches!(tail.kind(), K::MlArgument | K::CallTail) {
        return None;
    }
    let args = apply::Arguments::read(tail).ok()?;
    let [(None, x)] = args.items.as_slice() else {
        return None;
    };
    strip(x).ok()
}

impl Scope<'_, '_> {
    fn send(&mut self, node: &Node) -> Option<()> {
        if self.local {
            return None;
        }
        let chain = strip(node).ok()?;
        let [head, path, tail] = chain.children().collect::<Vec<_>>().try_into().ok()?;
        if head.kind() != K::IdentifierExpression
            || path.kind() != K::PathTail
            || selection::reference(&argument(&tail)?)? != self.xs
        {
            return None;
        }
        let owner = identifier(&head).ok()?;
        let catalog = &self.d.effects.catalog;
        let id = catalog
            .operation(&owner, &identifier(&path).ok()?, &head)
            .ok()??;
        let (op, payload, reply) = catalog.strict_operation(id, &owner, &head)?;
        if payload != Payload::List(Bound::scalar(Base::Int)) || reply != payload {
            return None;
        }
        self.body
            .push(format!(".send ({},{}) id", op.parent, op.op));
        Some(())
    }

    fn shots(&mut self, group: Group<'_>) -> Option<()> {
        let Group::Operand([head, tail]) = group else {
            let Group::Binary(Infix::Add, a, b) = group else {
                return None;
            };
            self.shots(*a)?;
            return self.shots(*b);
        };
        if head.kind() != K::IdentifierExpression {
            return None;
        }
        let name = identifier(head).ok()?;
        let install = name != self.k;
        let arg = argument(tail)?;
        let reply = if install {
            if name == self.action || name == self.xs {
                return None;
            }
            let target = self
                .d
                .dependency(self.f, &tokens(head).next()?)?
                .row_definition()?;
            if !std::ptr::eq(self.f, target.as_ref()) {
                return None;
            }
            let [k, tail] = arg.children().collect::<Vec<_>>().try_into().ok()?;
            if k.kind() != K::IdentifierExpression || identifier(&k).ok()? != self.k {
                return None;
            }
            argument(&tail)?
        } else {
            arg
        };
        let identity = selection::reference(&reply).as_ref() == Some(&self.xs);
        if self.local {
            return identity.then(|| self.body.push(install.to_string()));
        }
        let transform = if identity {
            "id".to_owned()
        } else {
            let nodes = reply.children().collect::<Vec<_>>();
            let Group::Binary(Infix::Add, l, r) =
                condition::parse_in(self.d.lib, self.d.link, &nodes, &reply).ok()?
            else {
                return None;
            };
            let (Group::Operand([xs]), Group::Operand([lit])) = (*l, *r) else {
                return None;
            };
            if xs.kind() != K::IdentifierExpression
                || identifier(xs).ok()? != self.xs
                || lit.kind() != K::ListExpression
            {
                return None;
            }
            let value = self.d.lib.integer(&one(lit, K::OperatorChain).ok()?).ok()?;
            let value = u64::try_from(value).ok()?;
            format!("(fun xs => xs ++ [{value}])")
        };
        self.body.push(format!(".resume {install} {transform}"));
        Some(())
    }
}
