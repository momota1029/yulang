//! §6.3. A binding preamble introduces dictionary requirements, never
//! method invocations. In particular it cannot produce a method row.
use super::*;

pub(super) fn declare(
    d: &Driver<'_>,
    g: &mut Graph,
    f: &Definition,
    variables: &HashMap<String, Id>,
) -> Check<()> {
    use attached::{PremiseKey, Upper};
    let site = &f.clauses[0];
    let mut operators = Vec::new();
    let mut displays = Vec::new();
    let conditions = attached::Conditions::read(
        &d.attached,
        &d.effects.catalog,
        variables,
        f.clauses.iter().cloned(),
        site,
        Some(&mut attached::BindingPremises {
            lib: d.lib,
            link: d.link,
            operators: &mut operators,
            displays: &mut displays,
        }),
    )?;
    // The projected result is already named by (receiver, role, field).
    // Do not drop a separate equation between unrelated projections.
    if !conditions.rows.is_empty()
        || conditions
            .values
            .values()
            .any(|&i| conditions.needs[i].role.projection.is_none())
        || conditions.needs.iter().any(|need| {
            let root = &conditions.needs[need.group];
            root.param != need.param || root.role.projection != need.role.projection
        })
    {
        return Err(unsupported(site));
    }
    for (input, role) in displays {
        g.request_format(input, role, true);
    }
    for (input, op) in operators {
        // No arithmetic site is emitted for a bare premise. The
        // ordinary sharing pass unifies it with actual operations.
        let carrier = g.port();
        g.flow(input, carrier);
        let result = if op == Arithmetic::Div {
            g.port()
        } else {
            carrier
        };
        g.request(carrier, result, op);
    }
    for need in conditions.needs {
        if need.row_upper.iter().any(Option::is_some) {
            return Err(unsupported(site));
        }
        let port = match need.key {
            PremiseKey::Unary => need.param,
            PremiseKey::Parameter(id) => id,
            PremiseKey::Fixed(b) => g.literal(Bound::scalar(b)),
            PremiseKey::Nominal(id) => {
                products::nominal(d, g, id, true).ok_or_else(|| unsupported(site))?
            }
        };
        let item = g.port();
        match need.upper {
            Some(Upper::Scalar(b)) => g.require(item, Bound::scalar(b)),
            Some(Upper::Nominal(id)) => {
                let target = products::nominal(d, g, id, false).ok_or_else(|| unsupported(site))?;
                g.flow(item, target);
            }
            None => (),
        }
        g.elements.push((
            need.param,
            Some(Selector {
                collection: false,
                explicit: true,
                consumed: Box::default(),
                member: None,
                port,
                rows: vec![],
                declaration: Some(need.role),
            }),
            item,
        ));
    }
    Ok(())
}
