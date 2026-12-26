//! §4. Constructors, including regular recursive parameters. Nullary
//! alternatives contribute no payload. Opening a constructor as a
//! function uses the same payload port as constructing the value.
use super::*;

impl Source<'_, '_> {
    pub(super) fn comparison_operand(&mut self, g: Group<'_>, op: Infix, now: Id) -> Option<Id> {
        if op == Infix::Eq
            && let Group::Operand(nodes) = &g
            && let Some((tag, args)) = self.d.derived_error(nodes, "eq")
        {
            return self.closed_variant(tag, args, now);
        }
        self.group(g, now)
    }

    fn visible_shape(&mut self, name: &str, site: &Node) -> Option<()> {
        if !self.d.bundled.visible(name, site) {
            self.schedule.invalid = Some(
                self.d
                    .locate(site, error(site, Cause::Unknown(name.to_owned()))),
            );
            return None;
        }
        Some(())
    }

    pub(super) fn shape_call(
        &mut self,
        name: &str,
        layout: &Arc<attached::Layout>,
        args: &mut &[Node],
        site: &Node,
        now: Id,
    ) -> Option<Id> {
        self.visible_shape(name, site)?;
        let shape = self.d.shapes.get(name)?;
        if layout.arrows {
            self.g.field_checks.push(args.first()?.clone());
        }
        let record = if shape.positional || shape.ordered.is_empty() && args.is_empty() {
            let mut fields = Product::new();
            for ((name, _), arg) in shape
                .ordered
                .iter()
                .zip(shape.positional_args(args, site).ok()?)
            {
                let value = self.actual(&arg, now)?;
                fields.insert(Field::Name(name.clone()), value);
            }
            let id = self.g.port();
            self.g.product(id, fields, true);
            id
        } else {
            let (arg, rest) = args.split_first()?;
            if !matches!(
                arg.kind(),
                K::MlArgument | K::CallTail | K::ColonApplicationTail
            ) {
                return None;
            }
            *args = rest;
            self.actual(&single(arg).ok()?, now)?
        };
        if (layout.fields.is_none() || text::opaque(name).is_some())
            && layout.arity == 0
            && !layout.arrows
        {
            return products::construct_closed(self.d, self.g, name, record);
        }
        if layout.nested() {
            return data_fields::construct(self.d, self.g, name, layout, record);
        }
        self.g.projected_receiver(name, layout, record)
    }

    pub(super) fn closed_variant(&mut self, tag: Tag, args: Vec<Node>, now: Id) -> Option<Id> {
        let key = self.d.attached.variants.get(&tag)?;
        let partial = matches!(tag, Tag::Enum(_)) && self.d.shapes.get(key)?.partial(&args);
        if let Tag::Enum(k) = tag
            && (self.d.attached.parameter_fields.contains_key(&k) || partial)
        {
            if let Some(site) = args.first() {
                self.visible_shape(key, site)?;
            }
            if self.d.attached.parameter_fields.contains_key(&k) {
                let ctor = self.constructor(k)?;
                return self.arguments(ctor, args.into_iter(), now);
            }
        }
        let (name, owner) = match tag {
            Tag::Enum(key) => (
                self.d.types.enum_name(key.owner),
                Nominal::MultiEnum(key.owner),
            ),
            Tag::Error(id) => {
                let name = self.d.effects.catalog.error_owner(id);
                (
                    name,
                    Nominal::Error {
                        parent: self.d.effects.catalog.error_parent(name)?,
                        unary: false,
                    },
                )
            }
            _ => return None,
        };
        let mut rest = args.as_slice();
        let inputs = if partial {
            self.variant_inputs(key, false)?
        } else if let Some(site) = args.first() {
            let shape = self.d.shapes.get(key)?;
            let layout = self.d.attached.layouts.get(key)?;
            if shape.positional {
                // The arity and order are known here. Connect each actual
                // to its column without building two synthetic records and
                // a discarded nominal receiver for this alternative.
                self.visible_shape(key, site)?;
                let args = shape.positional_args(&mut rest, site).ok()?;
                for (i, (arg, (_, ty))) in args.iter().zip(&shape.ordered).enumerate() {
                    let value = self.actual(arg, now)?;
                    let demand = if let Some(columns) = &layout.fields {
                        let attached::Column::Fixed(base) = columns[i].1 else {
                            return None;
                        };
                        products::leaf(self.g, Payload::Scalar(Bound::scalar(base)), false)?
                    } else {
                        products::closed_field(self.d, self.g, ty.as_ref()?, false)?
                    };
                    self.g.flow(value, demand);
                }
            } else {
                self.shape_call(key, layout, &mut rest, site, now)?;
            }
            vec![]
        } else if !self.d.shapes[key].ordered.is_empty() {
            return None;
        } else {
            vec![]
        };
        let params = self.g.port();
        self.g.product(params, Product::new(), true);
        let receiver = self.g.variant(
            Head {
                owner,
                name: name.into(),
                layout: Some(self.d.attached.sums.get(name)?.clone()),
            },
            params,
            true,
        );
        let receiver = self.curried(inputs, receiver);
        self.arguments(receiver, rest.iter().cloned(), now)
    }

    pub(super) fn initializer(
        &mut self,
        pattern: Option<&Node>,
        rhs: &Node,
        now: Id,
    ) -> Option<Id> {
        let expected = pattern
            .and_then(|p| p.children().find(|c| c.kind() == K::PatternTypeAnnotation))
            .and_then(|a| a.first_child());
        let catalog = &self.d.effects.catalog;
        let Some((id, parts)) = catalog.error_binding(rhs, expected.as_ref()).ok()? else {
            return self.expr(rhs, now);
        };
        self.error_value(id, &parts, now, rhs)
    }

    pub(super) fn error_value(
        &mut self,
        id: usize,
        parts: &[Node],
        now: Id,
        rhs: &Node,
    ) -> Option<Id> {
        let catalog = &self.d.effects.catalog;
        if self.d.attached.variants.contains_key(&Tag::Error(id)) {
            return self.closed_variant(
                Tag::Error(id),
                effects::Catalog::error_args(parts).to_vec(),
                now,
            );
        }
        let name = catalog.error_owner(id).to_owned();
        let (parent, arity) = catalog.error_head(&name)?;
        if arity > 1 {
            return None;
        }
        let input = catalog.error_input(id)?;
        let value = match effects::Catalog::error_args(parts).first() {
            None if catalog.nullary(id) => self.g.literal(Bound::UNIT),
            Some(arg) if arg.kind() == K::CallTail && arg.first_child().is_none() => {
                self.g.literal(Bound::UNIT)
            }
            Some(arg) => self.actual(&single(arg).ok()?, now)?,
            None => {
                self.schedule.invalid = Some(self.d.locate(rhs, error(rhs, Cause::Arity)));
                return None;
            }
        };
        let item = if input == Payload::Parameter(0) {
            value
        } else {
            self.require_payload(value, input)?;
            self.g.literal(Bound::NEVER)
        };
        Some(self.g.variant(
            Head {
                owner: Nominal::Error {
                    parent,
                    unary: arity == 1,
                },
                name: name.into(),
                layout: None,
            },
            item,
            true,
        ))
    }

    // §4.5. Positional fields are curried arguments. A record always
    // occupies one argument, including when there is just one field.
    pub(super) fn variant_inputs(&mut self, name: &str, provided: bool) -> Option<Vec<Id>> {
        let shape = self.d.shapes.get(name)?;
        let mut inputs = Vec::new();
        let mut fields = Product::new();
        for (label, ty) in &shape.ordered {
            let item = products::closed_field(self.d, self.g, ty.as_ref()?, provided)?;
            if shape.positional {
                inputs.push(item);
            } else {
                fields.insert(Field::Name(label.clone()), item);
            }
        }
        if !fields.is_empty() {
            let record = self.g.port();
            self.g.product(record, fields, provided);
            inputs.push(record);
        }
        Some(inputs)
    }

    pub(super) fn fixed_payload(&mut self, fields: &[Node], provided: bool) -> Option<Id> {
        let arg = self.g.port();
        if let [ty] = fields {
            annotate_value(self.d, self.g, arg, ty, provided)?;
        } else {
            let mut columns = Product::new();
            for (i, ty) in fields.iter().enumerate() {
                let item = self.g.port();
                annotate_value(self.d, self.g, item, ty, provided)?;
                columns.insert(Field::Index(i), item);
            }
            self.g.product(arg, columns, provided);
        }
        Some(arg)
    }

    pub(super) fn enum_slots(&mut self, owner: usize, arity: usize) -> Vec<Id> {
        let extra = self
            .d
            .attached
            .kinds
            .enum_fields
            .get(&owner)
            .map_or(0, Vec::len);
        (0..arity + extra).map(|_| self.g.port()).collect()
    }

    pub(super) fn parameter_inputs(
        &mut self,
        key: crate::effect::nominal::Key,
        items: &[Id],
        provided: bool,
    ) -> Option<Vec<Id>> {
        use attached::ParameterField::*;
        let layout = self.d.attached.variants.get(&Tag::Enum(key))?;
        let shape = self.d.shapes.get(layout)?;
        let types = self.d.attached.parameter_fields.get(&key)?;
        let mut inputs = Vec::new();
        let mut fields = Product::new();
        for ((name, _), ty) in shape.ordered.iter().zip(types.iter()) {
            let item = match *ty {
                Input(i) | Application(i) => items[i],
                List(i) => self.g.list(items[i], provided),
                Child | Children(_) | Optional => {
                    let child = self.g.enumeration(
                        key.owner,
                        self.d.types.enum_name(key.owner),
                        items,
                        provided,
                    );
                    if let Children(entry) = ty {
                        let item = if let Some(entry) = entry {
                            let key = products::leaf(
                                self.g,
                                Payload::Scalar(Bound::scalar(entry.base)),
                                provided,
                            )?;
                            let [a, b] = entry.pair(key, child);
                            let pair = self.g.port();
                            self.g.product(
                                pair,
                                Product::from([(Field::Index(0), a), (Field::Index(1), b)]),
                                provided,
                            );
                            pair
                        } else {
                            child
                        };
                        self.g.list(item, provided)
                    } else if matches!(ty, Optional) {
                        let [just, _] = self.d.lib.option_tags()?;
                        self.g.enumeration(
                            just.owner,
                            self.d.types.enum_name(just.owner),
                            &[child],
                            provided,
                        )
                    } else {
                        child
                    }
                }
                Scalar(b) => products::leaf(self.g, Payload::Scalar(Bound::scalar(b)), provided)?,
            };
            if shape.positional {
                inputs.push(item);
            } else {
                fields.insert(Field::Name(name.clone()), item);
            }
        }
        if !fields.is_empty() {
            let id = self.g.port();
            self.g.product(id, fields, provided);
            inputs.push(id);
        }
        Some(inputs)
    }

    fn curried(&mut self, inputs: Vec<Id>, mut out: Id) -> Id {
        for arg in inputs.into_iter().rev() {
            let row = self.g.row();
            out = self.g.arrow(arg, out, row);
        }
        out
    }

    pub(super) fn constructor(&mut self, key: crate::effect::nominal::Key) -> Option<Id> {
        let types = &self.d.types;
        let (arity, layout) = types.layout(key.owner);
        let items = self.enum_slots(key.owner, arity);
        let out =
            if self.d.lib.standard_entry && self.d.lib.exports.owner("range") == Some(key.owner) {
                self.g.literal(Bound::RANGE)
            } else {
                self.g
                    .enumeration(key.owner, types.enum_name(key.owner), &items, true)
            };
        if let Some(fields) = self.d.attached.kinds.enum_fields.get(&key.owner)
            && let Some(types) = self.d.attached.parameter_fields.get(&key)
        {
            // Keep every occurrence until saturation. Even if the first
            // argument fixes both the head and its tail, another argument
            // of a partial constructor must still agree when it arrives.
            let params = self
                .d
                .attached
                .kinds
                .parameters(kinds::Constructor::Enum(key.owner))?;
            let mut arguments = Vec::new();
            for &ty in types.iter() {
                match ty {
                    attached::ParameterField::Application(i) => {
                        arguments.push((params.fields[i - arity].clone(), items[i]));
                    }
                    attached::ParameterField::Input(i) | attached::ParameterField::List(i) => {
                        let (name, _) = params.slots.iter().find(|&(_, &j)| i == j)?;
                        arguments.push((
                            kinds::Term {
                                head: kinds::Head::Param(name.clone()),
                                args: Vec::new(),
                            },
                            items[i],
                        ));
                    }
                    _ => (),
                }
            }
            self.g.remember_arguments(&fields[0].1, Some(arguments));
        }
        if types.view_branch(key) {
            let part = self.g.list(items[0], false);
            let row = self.g.row();
            let rhs = self.g.arrow(part, out, row);
            let row = self.g.row();
            return Some(self.g.arrow(part, rhs, row));
        }
        if self.d.attached.parameter_fields.contains_key(&key) {
            let args = self.parameter_inputs(key, &items, false)?;
            return Some(self.curried(args, out));
        }
        if let Some(fields) = types.fixed_types(key) {
            let arg = self.fixed_payload(&fields, false)?;
            let row = self.g.row();
            return Some(self.g.arrow(arg, out, row));
        }
        if let Some(idx) = layout[key.tag] {
            let row = self.g.row();
            return Some(self.g.arrow(items[idx], out, row));
        }
        Some(out)
    }
}

impl Head {
    // The prelude owns this representation even if a local enum
    // exports constructors with exactly the same spelling.
    pub(in super::super) fn is_option(&self, d: &Driver<'_>) -> bool {
        matches!(self.owner, Nominal::Enum(owner)
            if d.lib.option_tags().is_some_and(|[just, _]| just.owner == owner))
    }
}

impl Driver<'_> {
    pub(in super::super::super) fn option_column_argument(&self, ty: &Node) -> Option<Node> {
        let (head, item) = unary_annotation(self, ty)?;
        head.is_option(self).then_some(item)
    }
}

pub(super) fn unary_annotation(d: &Driver<'_>, ty: &Node) -> Option<(Head, Node)> {
    let mut args = ty.children().peekable();
    args.next_if(|p| p.kind() == K::BracketRow);
    let qualified_opt = d.qualified_opt_annotation(ty);
    if qualified_opt {
        for _ in 0..3 {
            args.next()?;
        }
    }
    let owner = if qualified_opt {
        d.lib.exports.owner("opt")?
    } else {
        let (owner, length) = d.annotated_enum(ty)?;
        for _ in 0..length {
            args.next()?;
        }
        owner
    };
    let arg = args.next().filter(|p| p.kind() == K::TypeApplyArgument)?;
    if args.next().is_some() {
        return None;
    }
    if d.types.layout(owner).0 != 1 {
        return None;
    }
    let item = one(&arg, K::TypeExpression).ok()?;
    // The variant's child is a value port, not a suspended computation.
    let mut shape = item.clone();
    loop {
        if super::annotation(&shape).is_some() {
            return None;
        }
        let Ok(group) = one(&shape, K::ParenthesizedTypeGroup) else {
            break;
        };
        if syntax::comma(&group) {
            break;
        }
        let Ok(inner) = one(&group, K::TypeExpression) else {
            break;
        };
        shape = inner;
    }
    Some((
        Head {
            owner: Nominal::Enum(owner),
            layout: None,
            name: d.types.enum_name(owner).into(),
        },
        item,
    ))
}
