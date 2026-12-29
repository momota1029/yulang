//! Test-only export of the checked integer fragment. Resolve field names,
//! overloaded calls and operations through the compiler's own catalogs.
//! A term outside the fragment yields no certificate.
use super::*;
use crate::effect::nominal::syntax::{
    branch::condition::{self, Group},
    expressions::strip,
    operators::Infix,
};

fn key(op: &rows::Operation) -> String {
    format!("⟨{},{}⟩", op.parent, op.op)
}

impl Driver<'_> {
    pub(in super::super) fn recursive_report(&self) -> Option<Box<str>> {
        let first = self.attached.bodies.first()?;
        let [(field, Column::Fixed(Base::Int))] =
            self.attached.layouts.get(&first.owner)?.fields.as_deref()?
        else {
            return None;
        };
        let mut members = Vec::new();
        for body in &self.attached.bodies {
            if body.owner != first.owner
                || body.input != Input::Key(InputKey::Fixed(Base::Int))
                || body.wrapper.is_some()
                || body.output != Output::Direct(Column::Fixed(Base::Int))
                || !body.needs.is_empty()
            {
                return None;
            }
            members.push(self.integer_member(body, field)?);
        }
        Some(format!("[{}]", members.join(",")).into())
    }

    pub(super) fn integer_member(&self, body: &Body, field: &str) -> Option<String> {
        let term = Scope {
            d: self,
            body,
            field,
        }
        .expr(&body.expr)?;
        let declared = body.declared.iter().map(key).collect::<Vec<_>>().join(",");
        Some(format!("⟨[{declared}],{term}⟩"))
    }
}

struct Scope<'a, 'lib> {
    d: &'a Driver<'lib>,
    body: &'a Body,
    field: &'a str,
}

impl Scope<'_, '_> {
    fn expr(&self, n: &Node) -> Option<String> {
        let n = condition::body(n.clone()).ok()?;
        let ns = strip(&n).ok()?.children().collect::<Vec<_>>();
        self.group(condition::parse_in(self.d.lib, self.d.link, &ns, &n).ok()?)
    }

    fn branch(&self, n: &Node) -> Option<String> {
        let (mut arms, fallback) = control::branches(n, |test, body| Ok((test, body))).ok()?;
        let (test, yes) = arms.next()?;
        if arms.next().is_some() {
            return None;
        }
        let ns = strip(&test).ok()?.children().collect::<Vec<_>>();
        let Group::Binary(Infix::Eq, a, b) =
            condition::parse_in(self.d.lib, self.d.link, &ns, &test).ok()?
        else {
            return None;
        };
        let test = format!("(.sub {} {})", self.group(*a)?, self.group(*b)?);
        Some(format!(
            "(.ifZero {test} {} {})",
            self.expr(&yes)?,
            self.expr(&fallback?)?
        ))
    }

    fn group(&self, g: Group<'_>) -> Option<String> {
        match g {
            Group::Binary(op @ (Infix::Add | Infix::Sub), a, b) => {
                let op = if op == Infix::Add { "add" } else { "sub" };
                Some(format!("(.{op} {} {})", self.group(*a)?, self.group(*b)?))
            }
            Group::Operand([n]) => match n.kind() {
                K::IfExpression => self.branch(n),
                K::IntegerLiteral => {
                    let i = tokens(n).next()?.text().parse::<u64>().ok()?;
                    Some(format!("(.lit {i})"))
                }
                K::IdentifierExpression if identifier(n).ok()? == self.body.argument => {
                    Some(".arg".into())
                }
                K::ParenthesizedExpression => self.expr(&one(n, K::OperatorChain).ok()?),
                _ => None,
            },
            Group::Operand([recv, field, args @ ..])
                if field.kind() == K::FieldTail
                    && recv.kind() == K::IdentifierExpression
                    && identifier(recv).ok()? == self.body.receiver =>
            {
                let name = identifier(field).ok()?;
                if args.is_empty() && name == self.field {
                    return Some(".field".into());
                }
                let [tail] = args else { return None };
                let args = apply::Arguments::read(tail).ok()?;
                let [(None, arg)] = args.items.as_slice() else {
                    return None;
                };
                let int = Data::literal(Value::Num(0.into()));
                let (Method::Computed(j), _, _, _) = self
                    .d
                    .attached
                    .select(&self.body.owner, &name, &int, field)
                    .ok()?
                else {
                    return None;
                };
                Some(format!("(.member {j} {})", self.expr(arg)?))
            }
            Group::Operand([head, path, tail])
                if head.kind() == K::IdentifierExpression
                    && path.kind() == K::PathTail
                    && tail.kind() == K::CallTail
                    && tail.first_child().is_none() =>
            {
                let owner = identifier(head).ok()?;
                let catalog = &self.d.effects.catalog;
                let id = catalog
                    .operation(&owner, &identifier(path).ok()?, head)
                    .ok()??;
                let (op, input, output) = catalog.strict_operation(id, &owner, head)?;
                if input != rows::Payload::Scalar(rows::Bound::UNIT)
                    || output != rows::Payload::Scalar(rows::Bound::scalar(Base::Int))
                {
                    return None;
                }
                Some(format!("(.send {})", key(&op)))
            }
            _ => None,
        }
    }
}
