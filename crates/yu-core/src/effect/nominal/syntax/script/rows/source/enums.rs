//! §4. Constructors of non-recursive parameters. Nullary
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

    pub(super) fn shape_call(
        &mut self,
        name: &str,
        layout: &Arc<attached::Layout>,
        args: &mut &[Node],
        site: &Node,
        now: Id,
    ) -> Option<Id> {
        let shape = self.d.shapes.get(name)?;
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
        if layout.fields.is_none() && layout.arity == 0 {
            let mut fields = Product::new();
            for (key, ty) in &shape.ordered {
                let field = self.g.port();
                annotate_value(self.d, self.g, field, ty.as_ref()?, false)?;
                fields.insert(Field::Name(key.clone()), field);
            }
            let demand = self.g.port();
            self.g.product(demand, fields, false);
            self.g.flow(record, demand);
            return products::nominal(self.d, self.g, layout.id, true);
        }
        self.g.projected_receiver(name, layout, record)
    }

    pub(super) fn closed_variant(&mut self, tag: Tag, args: Vec<Node>, now: Id) -> Option<Id> {
        let key = self.d.attached.variants.get(&tag)?;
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
        if let Some(site) = args.first() {
            self.shape_call(key, self.d.attached.layouts.get(key)?, &mut rest, site, now)?;
        } else if !self.d.shapes[key].ordered.is_empty() {
            return None;
        }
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
        let (parent, arity) = catalog.family(&name, &parts[0])?;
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

    pub(super) fn enum_case(&mut self, block: &Node, subject: &Node, now: Id) -> Option<Id> {
        use super::super::super::super::case_table;
        let types = self.d.types_at(block);
        let mut owner = None;
        let mut covered = std::collections::HashSet::new();
        let mut wildcard = false;
        let mut items = Vec::new();
        let result = self.g.port();
        let value = self.expr(subject, now)?;
        let mut join = None;
        for arm in block.children().filter(|n| n.kind() == K::CaseArm) {
            let (pattern, guard, body) = control::case_arm(&arm).ok()?;
            if one(&pattern, K::IdentifierPattern)
                .is_ok_and(|n| identifier(&n).is_ok_and(|x| x == "_"))
            {
                if let Some(test) = guard {
                    self.condition(now, |s, r| s.expr(&test, r))?;
                } else {
                    wildcard = true;
                }
                let out = self.branch(&body, now, &mut join)?;
                self.g.flow(out, result);
                continue;
            }
            let mut parts = pattern.children().peekable();
            let head = parts.next()?;
            let pat = if let Some(path) = parts.next_if(|n| n.kind() == K::PatternPathTail) {
                let (family, last) = linked::member(
                    identifier(&head).ok()?,
                    path,
                    std::iter::from_fn(|| parts.next_if(|n| n.kind() == K::PatternPathTail)),
                )
                .ok()?;
                let key = types.constructor(types.owner(&family)?, &identifier(&last).ok()?)?;
                case_table::resolved_constructor(
                    types,
                    &pattern,
                    body,
                    owner,
                    (key.owner, key.tag),
                    parts,
                )
            } else {
                case_table::constructor(types, &pattern, body, owner)
            }
            .ok()?;
            if owner.is_none() {
                let arity = types.layout(pat.owner).0;
                items = (0..arity).map(|_| self.g.port()).collect();
                let name = types.enum_name(pat.owner);
                let expected = self.g.enumeration(pat.owner, name, &items, false);
                self.g.flow(value, expected);
                owner = Some(pat.owner);
            }
            let mut scope = self.params.clone();
            if let Some(binding) = pat.binder {
                scope.insert(binding, *items.get(pat.field?)?);
            }
            let mut nested = self.scoped(&scope);
            if let Some(test) = guard {
                nested.condition(now, |s, r| s.expr(&test, r))?;
            } else {
                covered.insert(pat.tag);
            }
            let out = nested.branch(&pat.rhs, now, &mut join)?;
            self.g.flow(out, result);
        }
        if !wildcard && covered.len() != types.count(owner?) {
            self.schedule.invalid = Some(
                self.d
                    .locate(subject, error(subject, Cause::NonExhaustiveCase)),
            );
            return None;
        }
        Some(result)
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

    pub(super) fn constructor(&mut self, key: crate::effect::nominal::Key) -> Option<Id> {
        let types = &self.d.types;
        let (arity, layout) = types.layout(key.owner);
        let items = (0..arity).map(|_| self.g.port()).collect::<Vec<_>>();
        let out =
            if self.d.lib.standard_entry && self.d.lib.exports.owner("range") == Some(key.owner) {
                self.g.literal(Bound::RANGE)
            } else {
                self.g
                    .enumeration(key.owner, types.enum_name(key.owner), &items, true)
            };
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

pub(super) fn annotation(d: &Driver<'_>, ty: &Node) -> Option<(Head, Bound)> {
    let mut args = ty.children().peekable();
    args.next_if(|p| p.kind() == K::BracketRow);
    let arg = args.next().filter(|p| p.kind() == K::TypeApplyArgument)?;
    if args.next().is_some() {
        return None;
    }
    let name = identifier(ty).ok()?;
    let owner = d.types_at(ty).owner(&name)?;
    if d.types.layout(owner).0 != 1 {
        return None;
    }
    let item = primitive(d, &one(&arg, K::TypeExpression).ok()?)?;
    Some((
        Head {
            owner: Nominal::Enum(owner),
            layout: None,
            name: name.into(),
        },
        item,
    ))
}
