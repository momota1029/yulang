//! Certify independence from captures and the receiver before replaying
//! rendering code. An empty declared row alone does not certify this.
use super::*;
use crate::effect::nominal::syntax::{
    branch::condition::{self, Group},
    format,
    message::Part,
    operators::Infix,
};

impl Catalog {
    pub(in super::super) fn closed_leaf(
        &self,
        lib: &Prelude,
        owner: &str,
        site: &Node,
    ) -> Option<()> {
        let layout = self.layouts.get(owner)?;
        if layout.arity != 0 {
            return None;
        }
        let text = Data::literal(Value::Text("".into()));
        let (Method::Computed(i), rule, _, _) =
            self.select(owner, "render_inline", &text, site).ok()?
        else {
            return None;
        };
        if !rule.needs.is_empty() {
            return None;
        }
        let body = self.bodies.get(*i)?;
        if body.second.is_some() {
            return None;
        }
        certify(lib, body)
    }

    pub(in super::super) fn closed_join(&self, lib: &Prelude, owner: &str) -> Option<()> {
        let layout = self.layouts.get(owner)?;
        let (join, _) = self.join_inline()?;
        if self.inherited(&join.name).next().is_some() {
            return None;
        }
        let pair = join
            .unary_instance(&ReceiverKey::Nominal(layout.id, owner.into()))
            .ok()?;
        let (_, j) = pair.methods.iter().find(|(m, _)| m.name == "join_inline")?;
        let body = self.bodies.get(*j)?;
        body.second.as_ref()?;
        certify(lib, body)
    }
}

fn certify(lib: &Prelude, body: &Body) -> Option<()> {
    if !body.needs.is_empty()
        || body.wrapper.is_some()
        || !body.declared.is_empty()
        || !body.projected.is_empty()
        || !matches!(body.output, Output::Direct(Column::Fixed(Base::Str)))
        || body.expr.kind() != K::OperatorChain
    {
        return None;
    }
    let ns = body.expr.children().collect::<Vec<_>>();
    let group = condition::parse(lib, &ns, &body.expr).ok()?;
    if !closed(group, body) {
        return None;
    }
    Some(())
}

// Use the ordinary operator grouping and interpolation parser. A method
// that reads any other name or calls a function must be lowered afresh.
fn closed(group: Group<'_>, body: &Body) -> bool {
    match group {
        Group::Operand([n]) if n.kind() == K::IdentifierExpression => plain_identifier(n)
            .is_some_and(|x| {
                !matches!(x, "_" | "true" | "false" | "ref")
                    && x != body.receiver
                    && (x == body.argument || Some(x) == body.second.as_deref())
            }),
        Group::Operand([n]) if n.kind() == K::StringLiteral => {
            format::parts(n).is_ok_and(|parts| parts.iter().all(|p| matches!(p, Part::Text(_))))
        }
        Group::Binary(Infix::Add, l, r) => closed(*l, body) && closed(*r, body),
        _ => false,
    }
}
