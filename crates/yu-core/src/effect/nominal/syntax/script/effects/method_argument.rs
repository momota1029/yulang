//! §6.1. A method may have an ordinary argument after selecting a
//! dictionary by receiver alone. Resolve its type once at declaration.
use super::*;

pub(in super::super) struct MethodArgument {
    parameter: Ty,
    call: Option<Call>,
}

struct Call {
    output: Ty,
    ops: Vec<rows::Operation>,
    grant: rows::Grant,
}

pub(in super::super) enum ArgumentShape<'a> {
    Value(rows::Payload),
    Function(rows::Payload, rows::Payload, &'a [rows::Operation]),
}

fn endpoint(types: &declarations::Scope, ty: &Node, arg: Option<Node>) -> Check<Ty> {
    let t = Ty::read(types, ty, arg)?;
    match t {
        Ty::Scalar(_) | Ty::List(_) | Ty::Unit => Ok(t),
        _ => Err(unsupported(ty)),
    }
}

// A method and its callback each consume exactly one argument.
fn split(sig: &Node) -> Check<(Option<Node>, Node)> {
    let mut parts = sig.children().peekable();
    let input = parts.next_if(Ty::argument);
    let tail = parts.next().ok_or_else(|| unsupported(sig))?;
    if parts.next().is_some()
        || tail.kind() != K::TypeArrowTail
        || !tokens(&tail).map(|t| t.kind()).eq([K::Arrow])
    {
        return Err(unsupported(sig));
    }
    Ok((input, tail))
}

impl MethodArgument {
    pub(in super::super) fn scalar(base: Base) -> Self {
        Self {
            parameter: Ty::Scalar(base),
            call: None,
        }
    }

    pub(in super::super) fn read(
        types: &declarations::Scope,
        effects: &Catalog,
        sig: &Node,
    ) -> Check<Self> {
        let (input, _) = split(sig)?;
        if let Some(group) = &input
            && group.kind() == K::ParenthesizedTypeGroup
            && group.first_child().is_some()
            && tokens(sig).next().is_none()
        {
            let ty = one(group, K::TypeExpression)?;
            let (arg, arrow) = split(&ty)?;
            let parameter = endpoint(types, &ty, arg)?;
            let result = one(&arrow, K::TypeExpression)?;
            let mut parts = result.children().peekable();
            let row = parts.next_if(|n| n.kind() == K::BracketRow);
            let arg = parts.next_if(Ty::argument);
            if parts.next().is_some() {
                return Err(unsupported(&result));
            }
            let output = endpoint(types, &result, arg)?;
            let (ops, grant) = match row {
                Some(row) => (
                    attached::Contract::fixed_row(effects, &row)?,
                    Driver::grant(effects.permission(&row)?, Some(row))?,
                ),
                None => (Vec::new(), rows::Grant::default()),
            };
            return Ok(Self {
                parameter,
                call: Some(Call { output, ops, grant }),
            });
        }
        Ok(Self {
            parameter: endpoint(types, sig, input)?,
            call: None,
        })
    }

    pub(in super::super) fn grant(&self) -> Option<&rows::Grant> {
        self.call
            .as_ref()
            .map(|c| &c.grant)
            .filter(|g| !g.names.is_empty())
    }

    pub(in super::super) fn shape(&self) -> ArgumentShape<'_> {
        let input = self.parameter.payload().expect("closed method input");
        match &self.call {
            None => ArgumentShape::Value(input),
            Some(c) => ArgumentShape::Function(
                input,
                c.output.payload().expect("closed callback result"),
                &c.ops,
            ),
        }
    }

    pub(in super::super) fn bind(
        &self,
        d: &mut Driver<'_>,
        origin: &Env,
        value: Data,
        site: &Node,
    ) -> Check<Data> {
        if let Some(c) = &self.call {
            if !value.callable() {
                return Err(value.incompatible(site, "function"));
            }
            return Ok(Callback::packet(
                origin,
                value,
                c.grant.permission.clone(),
                &mut d.effects.crossings,
                (Some(self.parameter), Some(c.output)),
                d.casts.module(site),
            ));
        }
        let value = match self.parameter {
            Ty::Scalar(base) => {
                let expected = rows::Expected::Name(base.name().into());
                d.enter_inferred(value, &expected, false, site)?
            }
            _ => value,
        };
        Ok(d.typed_port(value, self.parameter, site)?
            .data(Some(self.parameter)))
    }
}
