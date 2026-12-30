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
    d: &Driver<'_>,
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
    // A constructor parameter can occur at several argument types.
    // Store one *saturated* field port per occurrence. Sharing a single
    // list port here would incorrectly equate their element types.
    let mut check = None;
    if !d.attached.kinds.higher.is_empty()
        && d.attached
            .kinds
            .higher
            .contains_key(&kinds::Constructor::Structure(layout.id))
        && let Some(shape) = d.shapes.get(name)
    {
        for ty in shape.constructor_fields(d) {
            let id = g.port();
            args.insert(Field::Index(slots.len()), id);
            slots.push(id);
            check.get_or_insert(ty);
        }
    }
    let tuple = g.port();
    g.product(tuple, args, provided);
    let head = Head {
        owner: Nominal::projected(name, layout.id),
        name: name.into(),
        layout: Some(layout.clone()),
    };
    let nominal = g.variant(head, tuple, provided);
    if let Some(site) = check {
        g.check_structure_at(nominal, site);
    }
    Arguments { nominal, slots }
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
    let args = arguments(d, g, name, layout, false);
    g.flow(receiver, args.nominal);
    let shape = d.shapes.get(name)?;
    // Unlike a simple read, a function can consume an owner
    // parameter, even under further arrows.
    if layout.arrows
        && ty.descendants().any(|n| {
            acts::variable(&n).is_ok_and(|name| shape.slot(&name).is_some_and(|i| !layout.rows[i]))
        })
    {
        g.flow(args.nominal, receiver);
    }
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
    let args = arguments(d, g, name, layout, true);
    let shape = d.shapes.get(name)?;
    let mut fields = Product::new();
    for (key, _) in &shape.ordered {
        let value = field(d, g, shape, layout, &args, &shape.types[key], false)?;
        fields.insert(Field::Name(key.clone()), value);
    }
    let demand = g.port();
    g.product(demand, fields, false);
    g.invariant_parameters(
        (0..layout.arity)
            .filter(|&i| layout.invariant_parameter(i) || layout.recursive)
            .map(|i| args.slots[i]),
    );
    let record = g.constructor_record(record, demand);
    let record = g.expected(record, demand);
    g.flow(record, demand);
    Some(args.nominal)
}

// A recursive occurrence refers to the same argument slots, without
// expanding the children. Its list, option or keyed pair has the same
// shape whether it belongs to a struct or an enum.
pub(super) fn child_field(
    d: &Driver<'_>,
    g: &mut Graph,
    ty: attached::ParameterField,
    child: Id,
    provided: bool,
) -> Option<Id> {
    use attached::ParameterField::*;
    Some(if let Children(entry) = ty {
        let item = if let Some(entry) = entry {
            let key = products::leaf(g, Payload::Scalar(Bound::scalar(entry.base)), provided)?;
            let [a, b] = entry.pair(key, child);
            let pair = g.port();
            g.product(
                pair,
                Product::from([(Field::Index(0), a), (Field::Index(1), b)]),
                provided,
            );
            pair
        } else {
            child
        };
        g.list(item, provided)
    } else if matches!(ty, Optional) {
        let [just, _] = d.lib.option_tags()?;
        g.enumeration(
            just.owner,
            d.types.enum_name(just.owner),
            &[child],
            provided,
        )
    } else {
        child
    })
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
        if args.slots.len() > layout.arity
            && let Some(index) = shape.constructor_fields(d).position(|field| field == ty)
        {
            return Some(args.slots[layout.arity + index]);
        }
        if let Some((path, slot)) = shape.collections.get(ty) {
            let field = g.port();
            bind_collection(d, g, field, path, value(*slot)?, provided)?;
            if provided {
                g.supply_field(field);
            }
            return Some(field);
        }
        if let Ok(key) = acts::variable(ty) {
            return value(shape.slot(&key)?);
        }
        if layout.recursive && layout.arity != 0 {
            use attached::ParameterField::{Child, Children, Optional};
            let head = g.declared_head(args.nominal)?;
            let name = head.name.rsplit("::").next()?;
            if let Ok(kind @ (Child | Children(_) | Optional)) =
                d.parameter_field(name, layout.arity, shape, ty)
            {
                let head = head.clone();
                let mut columns = Product::new();
                for i in 0..layout.arity {
                    let slot = g.nominal_slot(layout, i, value(i)?, provided);
                    columns.insert(Field::Index(i), slot);
                }
                let tuple = g.port();
                g.product(tuple, columns, provided);
                let child = g.variant(head, tuple, provided);
                return child_field(d, g, kind, child, provided);
            }
        }
        // A parameter of a stored enum can also occur in a function
        // field. Bind both to the same owner slots, even for a nullary
        // constructor with no payload from which to infer the arguments.
        if let Some((owner, slots)) = shape.applied_enums.get(ty) {
            let name = identifier(ty).ok()?;
            let items = slots
                .iter()
                .copied()
                .map(value)
                .collect::<Option<Vec<_>>>()?;
            return Some(g.enumeration(*owner, &name, &items, provided));
        }
        if let Some((inner, slots)) = shape.applied_structs.get(ty) {
            let mut fields = Product::new();
            for (i, &slot) in slots.iter().enumerate() {
                if inner.layout.rows[i] != layout.rows[slot] {
                    return None;
                }
                let part = if layout.rows[slot] {
                    row_argument(g, args.slots[slot])
                } else {
                    g.nominal_slot(&inner.layout, i, value(slot)?, provided)
                };
                fields.insert(Field::Index(i), part);
            }
            let tuple = g.port();
            g.product(tuple, fields, provided);
            let head = Head {
                owner: Nominal::projected(&inner.name, inner.layout.id),
                name: inner.name.as_str().into(),
                layout: Some(inner.layout.clone()),
            };
            return Some(g.variant(head, tuple, provided));
        }
        if let Some(term) = d.mixed_structure(ty) {
            // MixedArguments.feasible_iff. Each occurrence shares its
            // parent's port, including reordered and repeated arguments.
            let mut vars = HashMap::new();
            for arg in &term.args {
                if let kinds::Head::Param(name) = &arg.head {
                    vars.insert(name.clone(), value(shape.slot(name)?)?);
                }
            }
            return g.term_port(d, &term, &mut vars, provided, None);
        }
        return products::closed_field(d, g, ty, provided);
    };
    let mut scope = Scope {
        shape,
        layout,
        args,
        checking: !provided,
        values: HashMap::new(),
        rows: HashMap::new(),
    };
    let fun = scope.arrow(d, g, ty, arrow, provided)?;
    if scope.checking {
        for local in scope.rows.into_values() {
            let now = g.row();
            g.local_rows.push((vec![local], now, args.nominal));
        }
    }
    Some(fun)
}

// Use the same leaf port for every occurrence of a named argument.
// As in annotate_value, list centers follow the annotation direction
// and an option declares its constructor without supplying a payload.
pub(super) fn bind_collection(
    d: &Driver<'_>,
    g: &mut Graph,
    mut port: Id,
    path: &[syntax::Collection],
    leaf: Id,
    input: bool,
) -> Option<()> {
    for (index, layer) in path.iter().enumerate() {
        let child = if index + 1 == path.len() {
            leaf
        } else {
            g.port()
        };
        match layer {
            syntax::Collection::List(t) => {
                g.bind_list(port, child, input);
                g.set_container(port, t);
            }
            syntax::Collection::Opt(t) => {
                let (head, _) = enums::unary_annotation(d, t)?;
                g.annotate_variant(port, head, child);
            }
        }
        port = child;
    }
    Some(())
}

// §4.6. One binder per field, shared across all of its arrow stages.
// The owner slots are outside that binder, including in negative positions.
struct Scope<'a> {
    shape: &'a attached::Shape,
    layout: &'a attached::Layout,
    args: &'a Arguments,
    checking: bool,
    values: HashMap<String, Id>,
    rows: HashMap<String, Id>,
}

impl Scope<'_> {
    fn endpoint(&mut self, d: &Driver<'_>, g: &mut Graph, ty: &Node, provided: bool) -> Option<Id> {
        if let Ok(key) = acts::variable(ty) {
            if let Some(i) = self.shape.slot(&key) {
                return (!self.layout.rows[i]).then_some(self.args.slots[i]);
            }
            if self.rows.contains_key(&key) {
                return None;
            }
            return Some(*self.values.entry(key).or_insert_with(|| {
                if self.checking {
                    g.rigid(self.args.nominal)
                } else {
                    g.port()
                }
            }));
        }
        if let Some(group) = ty
            .children()
            .find(|n| n.kind() == K::ParenthesizedTypeGroup)
            && let Ok(inner) = one(&group, K::TypeExpression)
            && let Some(arrow) = inner.last_child().filter(|n| n.kind() == K::TypeArrowTail)
        {
            return self.arrow(d, g, &inner, arrow, provided);
        }
        products::endpoint(d, g, d.field_endpoint(ty).ok()??, provided)
    }

    fn arrow(
        &mut self,
        d: &Driver<'_>,
        g: &mut Graph,
        ty: &Node,
        arrow: Node,
        provided: bool,
    ) -> Option<Id> {
        if !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow]) {
            return None;
        }
        let result = one(&arrow, K::TypeExpression).ok()?;
        let input = self.endpoint(d, g, ty, !provided)?;
        let output =
            if let Some(next) = result.last_child().filter(|n| n.kind() == K::TypeArrowTail) {
                self.arrow(d, g, &result, next, provided)?
            } else {
                self.endpoint(d, g, &result, provided)?
            };
        let latent = g.row();
        let fun = g.arrow(input, output, latent);
        if !provided {
            g.callable(fun);
        }
        let Some(row) = annotation(&result) else {
            if !provided {
                if self.checking {
                    g.check_stored_row(latent, Arc::from([]), false);
                } else {
                    g.pure_rows.push(latent);
                }
            }
            return Some(fun);
        };
        let catalog = &d.effects.catalog;
        let fields = catalog.field_row(&row, self.shape).ok()?;
        let value = |index: usize| (!self.layout.rows[index]).then_some(self.args.slots[index]);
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
        let tail = fields.tail.map(|i| self.args.slots[i]);
        let local = if let Some(key) = fields.local {
            if self.values.contains_key(&key) {
                return None;
            }
            Some(*self.rows.entry(key).or_insert_with(|| g.row()))
        } else {
            None
        };
        if provided {
            for source in tail.into_iter().chain(local) {
                g.include(source, latent);
            }
        } else if self.checking && local.is_none() && tail.is_none() {
            g.check_stored_row(latent, keys.into(), false);
        } else if self.checking {
            // The caller can choose the empty row. Concrete operations
            // must fit the owner's part even when a local tail is present.
            let rest = tail.unwrap_or_else(|| g.row());
            let boundary = g.residual(latent, keys, rest);
            if let Some(local) = local {
                g.field_limits.insert(boundary, local);
            }
            if tail.is_none() {
                g.pure_rows.push(rest);
            }
        } else {
            // Opening a callback input supplies the caller's choice.
            let rest = local.or(tail).unwrap_or_else(|| g.row());
            g.residual(latent, keys, rest);
            if local.is_none() && tail.is_none() {
                g.pure_rows.push(rest);
            }
        }
        Some(fun)
    }
}
