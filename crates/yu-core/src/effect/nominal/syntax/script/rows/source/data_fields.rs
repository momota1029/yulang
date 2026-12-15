//! §4.6, §5.1a. A nominal parameter can carry the residual of a stored
//! function. Its value arguments and row arguments occupy the original
//! declaration slots, irrespective of the order of field projections.
use super::super::super::super::acts;
use super::*;

pub(super) fn row_argument(g: &mut Graph, row: Id) -> Id {
    let unit = g.port();
    g.annotate(unit, Bound::UNIT);
    g.arrow(unit, unit, row)
}

struct Arguments {
    nominal: Id,
    slots: Vec<Id>,
}

fn arguments(
    g: &mut Graph,
    name: &str,
    layout: &Arc<attached::Layout>,
    provided: bool,
) -> Arguments {
    let mut args = Product::new();
    let mut slots = Vec::new();
    for (index, is_row) in layout.rows.iter().enumerate() {
        let (id, value) = if *is_row {
            let r = g.row();
            (r, row_argument(g, r))
        } else {
            let x = g.port();
            (x, g.nominal_slot(layout, index, x, provided))
        };
        args.insert(Field::Index(index), value);
        slots.push(id);
    }
    let tuple = g.port();
    g.product(tuple, args, provided);
    let head = Head {
        owner: Nominal::projected(name, layout.id),
        name: name.into(),
        layout: Some(layout.clone()),
    };
    Arguments {
        nominal: g.variant(head, tuple, provided),
        slots,
    }
}

pub(super) fn project(
    d: &Driver<'_>,
    g: &mut Graph,
    receiver: Id,
    name: &str,
    layout: &Arc<attached::Layout>,
    ty: &Node,
    write: Option<Id>,
) -> Option<Id> {
    let args = arguments(g, name, layout, false);
    g.flow(receiver, args.nominal);
    let shape = d.shapes.get(name)?;
    if let Some(value) = write {
        let target = field(d, g, shape, layout, &args, ty, false)?;
        g.flow(value, target);
        g.flow(args.nominal, receiver);
    }
    field(d, g, shape, layout, &args, ty, true)
}

pub(super) fn construct(
    d: &Driver<'_>,
    g: &mut Graph,
    name: &str,
    layout: &Arc<attached::Layout>,
    record: Id,
) -> Option<Id> {
    let args = arguments(g, name, layout, true);
    let shape = d.shapes.get(name)?;
    let mut fields = Product::new();
    for (key, _) in &shape.ordered {
        let value = field(d, g, shape, layout, &args, &shape.types[key], false)?;
        fields.insert(Field::Name(key.clone()), value);
    }
    let demand = g.port();
    g.product(demand, fields, false);
    g.flow(record, demand);
    Some(args.nominal)
}

fn field(
    d: &Driver<'_>,
    g: &mut Graph,
    shape: &attached::Shape,
    layout: &attached::Layout,
    args: &Arguments,
    ty: &Node,
    provided: bool,
) -> Option<Id> {
    let value = |index: usize| (!layout.rows[index]).then_some(args.slots[index]);
    let Some(arrow) = ty.last_child().filter(|t| t.kind() == K::TypeArrowTail) else {
        if let Some(Some(key)) = syntax::open_list_element(ty) {
            return Some(g.list(value(shape.slot(&key)?)?, provided));
        }
        if let Ok(key) = acts::variable(ty) {
            return value(shape.slot(&key)?);
        }
        return products::closed_field(d, g, ty, provided);
    };
    let result = one(&arrow, K::TypeExpression).ok()?;
    let row = annotation(&result)?;
    let catalog = &d.effects.catalog;
    let fields = catalog.field_row(&row, shape).ok()?;
    let cb = d.field_endpoints(ty, arrow).ok()?;
    let input = products::endpoint(d, g, cb.input?, !provided)?;
    let output = products::endpoint(d, g, cb.output?, provided)?;
    let latent = g.row();
    let mut keys = Vec::new();
    for (owner, parent, positions) in fields.named {
        let values = positions
            .into_iter()
            .map(value)
            .collect::<Option<Vec<_>>>()?;
        for id in catalog.family_members(parent) {
            let (op, input, output) = catalog.strict_operation(id, &owner, &row)?;
            keys.push((op.parent, op.op));
            if let Some(family) = catalog.row_family(id) {
                let parameter = |p: Payload| p.position().map(|i| (i, values[i]));
                g.exchange(
                    latent,
                    Exchange {
                        family,
                        key: (op.parent, op.op),
                        action: (!provided).then_some(latent),
                        consumed: false,
                        callbacks: Box::default(),
                        payload: parameter(input),
                        reply: parameter(output),
                    },
                );
            }
            if provided {
                g.emit(op, latent);
            }
        }
    }
    let fun = g.arrow(input, output, latent);
    if provided {
        if let Some(i) = fields.tail {
            g.include(args.slots[i], latent);
        }
    } else {
        g.callable(fun);
        let tail = fields
            .tail
            .map(|i| args.slots[i])
            .unwrap_or_else(|| g.row());
        g.residual(latent, keys, tail);
        if fields.tail.is_none() {
            g.pure_rows.push(tail);
        }
    }
    Some(fun)
}
