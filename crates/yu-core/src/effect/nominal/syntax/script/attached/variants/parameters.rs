//! §4.5. All occurrences of a parameter in a constructor refer to the
//! same slot. A recursive occurrence returns to the same owner and
//! applies those slots in declaration order, without expanding itself.
use super::*;
use crate::effect::nominal::Key;

#[derive(Clone, Copy, Debug)]
pub(in super::super::super) enum ParameterField {
    Input(usize),
    Application(usize),
    Scalar(Base),
    Child,
    Optional,
    Children(Option<lists::Entry>),
    List(usize),
}

impl Driver<'_> {
    pub(in super::super::super) fn declare_products(
        &mut self,
        owner: usize,
        name: &str,
        decl: &Node,
    ) -> Check<()> {
        let mut applications = Vec::new();
        let arity = self.types.layout(owner).0;
        for variant in decl.children().filter(|n| n.kind() == K::EnumVariant) {
            let label = identifier(&variant)?;
            let key = self
                .types
                .constructor(owner, &label)
                .ok_or_else(|| unsupported(&variant))?;
            // A closed bundled constructor also needs resolved fields:
            // decoding its detached syntax in the caller's type scope
            // could capture a local enum of the same name.
            if !self.types.compound(key)
                && !(self.types.layout(owner).0 == 0 && self.types.unary(key))
            {
                continue;
            }
            let shape = Rc::new(Shape::read_as(self, decl, &variant)?);
            let fields = shape
                .ordered
                .iter()
                .map(|(k, _)| {
                    let ty = &shape.types[k];
                    if kinds::applied(ty) {
                        for part in ty.descendants().filter(|n| n.kind() == K::TypeExpression) {
                            if let Some(var) = tokens(&part).next()
                                && var.kind() == K::SigilIdentifier
                                && shape.slot(var.text()).is_none()
                            {
                                return Err(error(&part, Cause::Unknown(var.text().into())));
                            }
                        }
                        let slot = arity + applications.len();
                        applications.push((shape.clone(), ty.clone()));
                        return Ok(ParameterField::Application(slot));
                    }
                    self.parameter_field(self.types.enum_name(owner), arity, &shape, ty)
                })
                .collect::<Check<Rc<[_]>>>()?;
            let layout = format!("{name}::{label}");
            self.attached.register_shape(&layout, &shape);
            self.shapes.insert(layout.clone(), shape);
            self.attached.variants.insert(Tag::Enum(key), layout);
            self.attached.parameter_fields.insert(key, fields);
        }
        if !applications.is_empty() {
            self.attached.kinds.enum_fields.insert(owner, applications);
        }
        Ok(())
    }

    /// §6.5. A parameter below a list or a recursive occurrence has one
    /// center. Only a direct payload can be converted in place.
    pub(in super::super::super) fn covariant_enum(&self, owner: usize) -> bool {
        let (_, layout) = self.types.layout(owner);
        layout.iter().enumerate().all(|(tag, parameter)| {
            let key = Key { owner, tag };
            parameter.is_some()
                || !self.types.unary(key)
                || self.attached.parameter_fields.get(&key).is_some_and(|xs| {
                    xs.iter()
                        .all(|x| matches!(x, ParameterField::Input(_) | ParameterField::Scalar(_)))
                })
        })
    }

    pub(in super::super::super) fn parameter_field(
        &self,
        owner: &str,
        arity: usize,
        shape: &Shape,
        ty: &Node,
    ) -> Check<ParameterField> {
        let inner = product::transparent_type_group(ty, false);
        let ty = inner.as_ref().unwrap_or(ty);
        if let Ok(var) = bare_variable(ty) {
            return shape
                .slot(&var)
                .map(ParameterField::Input)
                .ok_or_else(|| error(ty, Cause::Unknown(var)));
        }
        if let Some(item) = self.option_column_argument(ty)
            && matches!(
                self.parameter_field(owner, arity, shape, &item)?,
                ParameterField::Child
            )
        {
            return Ok(ParameterField::Optional);
        }
        let name = identifier(ty)?;
        if name == owner {
            let mut args = ty.children();
            for i in 0..arity {
                let arg = args
                    .next()
                    .filter(|v| v.kind() == K::TypeApplyArgument)
                    .ok_or_else(|| error(ty, Cause::Arity))?;
                let value = one(&arg, K::TypeExpression)?;
                let key = bare_variable(&value)?;
                let found = shape
                    .slot(&key)
                    .ok_or_else(|| error(&value, Cause::Unknown(key)))?;
                if i != found {
                    return Err(unsupported(&value));
                }
            }
            if args.next().is_some() {
                return Err(error(ty, Cause::Arity));
            }
            return Ok(ParameterField::Child);
        }
        // Only the declared standard list can supply an invariant list field.
        // Arrays have a distinct head; leave them to their own representation.
        if matches!(name.as_str(), "list" | "std") && kinds::standard_list_head(self, ty) {
            let application = if name == "list" {
                one(ty, K::TypeApplyArgument)?
            } else {
                if ty.children().any(|p| p.kind() == K::BracketRow) {
                    return Err(unsupported(ty));
                }
                self.annotation_list_argument(ty)?
            };
            let item = one(&application, K::TypeExpression)?;
            if let Ok(group) = one(&item, K::ParenthesizedTypeGroup)
                && let Ok(pair) = children(&group, [K::TypeExpression; 2])
            {
                for scalar in [0, 1] {
                    if let ParameterField::Scalar(base) =
                        self.parameter_field(owner, arity, shape, &pair[scalar])?
                        && matches!(
                            self.parameter_field(owner, arity, shape, &pair[1 - scalar])?,
                            ParameterField::Child
                        )
                    {
                        return Ok(ParameterField::Children(Some(lists::Entry {
                            base,
                            scalar,
                        })));
                    }
                }
                return Err(unsupported(ty));
            }
            return match self.parameter_field(owner, arity, shape, &item)? {
                ParameterField::Child => Ok(ParameterField::Children(None)),
                ParameterField::Input(i) => Ok(ParameterField::List(i)),
                _ => Err(unsupported(ty)),
            };
        }
        if super::super::super::super::aliases::atomic(ty)
            && let Some(base) = self.resolved_scalar_center(ty)
        {
            return Ok(ParameterField::Scalar(base));
        }
        Err(unsupported(ty))
    }

    pub(in super::super::super) fn check_product_parameters(
        &mut self,
        key: Key,
        payload: Data,
        args: &[Node],
        ty: &Node,
        packed: bool,
        site: &Node,
    ) -> Check<Data> {
        let tag = Tag::Enum(key);
        let shape = self.shapes[&self.attached.variants[&tag]].clone();
        let fields = self.attached.parameter_fields[&key].clone();
        let payload = self.check_parameters(payload, &shape, &fields, args, ty, packed, site)?;
        Ok(tag.build(payload))
    }

    // A finite input can be inspected recursively. For an already
    // packed value, check its one record template just once.
    pub(in super::super::super) fn check_record_parameters(
        &mut self,
        id: usize,
        value: Data,
        ty: &Node,
        site: &Node,
    ) -> Check<Data> {
        let (name, layout) = self
            .attached
            .layout_by_id(id)
            .ok_or_else(|| mismatch(site))?;
        let expected = self
            .link
            .and_then(|link| link.applied_structure_annotation(ty))
            .map(str::to_owned)
            .unwrap_or(identifier(ty)?);
        if name.as_ref() != expected {
            return Err(mismatch(site));
        }
        let args = ty
            .children()
            .skip_while(|n| matches!(n.kind(), K::BracketRow | K::TypePathTail))
            .map(|part| {
                if part.kind() == K::TypeApplyArgument {
                    one(&part, K::TypeExpression)
                } else {
                    Err(unsupported(&part))
                }
            })
            .collect::<Check<Vec<_>>>()?;
        if layout.arity != args.len() {
            return Err(error(ty, Cause::Arity));
        }
        if args
            .iter()
            .all(|x| bare_variable(x).is_ok() || identifier(x).is_ok_and(|s| s == "_"))
        {
            return Ok(value);
        }
        let shape = self.shapes[name.as_ref()].clone();
        let fields = shape
            .ordered
            .iter()
            .map(|(k, _)| self.parameter_field(name, layout.arity, &shape, &shape.types[k]))
            .collect::<Check<Vec<_>>>()?;
        match value {
            Data::Variant(i, ref origin) => {
                self.dispatch_variant(i, origin.clone(), site, |d, v| {
                    d.check_parameters(v, &shape, &fields, &args, ty, true, site)
                        .map(|_| Data::unit())
                })?;
                Ok(value)
            }
            _ => self.check_parameters(value, &shape, &fields, &args, ty, false, site),
        }
    }

    fn check_parameters(
        &mut self,
        mut payload: Data,
        shape: &Shape,
        fields: &[ParameterField],
        args: &[Node],
        ty: &Node,
        packed: bool,
        site: &Node,
    ) -> Check<Data> {
        let open = |ty: &Node| bare_variable(ty).is_ok() || identifier(ty).is_ok_and(|s| s == "_");
        for (i, &field) in fields.iter().enumerate() {
            let slot = if !shape.positional {
                let Data::Record(_, xs) = &mut payload else {
                    return Err(mismatch(site));
                };
                Rc::make_mut(xs)
                    .get_mut(&shape.ordered[i].0)
                    .ok_or_else(|| mismatch(site))?
            } else if fields.len() > 1 {
                let Data::Tuple(xs) = &mut payload else {
                    return Err(mismatch(site));
                };
                Rc::make_mut(xs).get_mut(i).ok_or_else(|| mismatch(site))?
            } else {
                &mut payload
            };
            match field {
                ParameterField::Input(k) if !open(&args[k]) => {
                    *slot = self.expect(slot.clone(), &args[k], site)?;
                }
                ParameterField::List(k) if !open(&args[k]) => {
                    if let Data::Sequence(j) = slot {
                        let name = identifier(&args[k])?;
                        if let Some(base) = self
                            .types_at(&args[k])
                            .aliases
                            .primitive_at(&args[k], &name)
                        {
                            *j = self.pin_list(*j, base, site)?;
                        }
                    }
                }
                ParameterField::Child => {
                    if !packed {
                        *slot = self.expect(slot.clone(), ty, site)?;
                    }
                }
                ParameterField::Optional if !packed => {
                    let [just, nil] = self.lib.option_tags().ok_or_else(|| unsupported(site))?;
                    let check = |d: &mut Self, v: Data| match v {
                        Data::Symbol(Tag::Enum(k), Some(child)) if k == just => Ok(
                            Tag::Enum(k).build(d.expect(Rc::unwrap_or_clone(child), ty, site)?)
                        ),
                        Data::Symbol(Tag::Enum(k), None) if k == nil => Ok(v),
                        _ => Err(mismatch(site)),
                    };
                    *slot = match slot.clone() {
                        Data::Variant(i, origin) => {
                            self.dispatch_variant(i, origin, site, check)?
                        }
                        v => check(self, v)?,
                    };
                }
                ParameterField::Children(entry) => {
                    if let Data::List(xs) = slot {
                        let checked = xs
                            .iter()
                            .map(|v| {
                                if let Some(entry) = entry {
                                    let (key, child) =
                                        entry.split(v).ok_or_else(|| mismatch(site))?;
                                    let child = self.expect(child.clone(), ty, site)?;
                                    Ok(Data::Tuple(entry.pair(key.clone(), child).into()))
                                } else {
                                    self.expect(v.clone(), ty, site)
                                }
                            })
                            .collect::<Check<_>>()?;
                        *xs = xs.rebuild(checked);
                    }
                }
                _ => {}
            }
        }
        Ok(payload)
    }

    pub(in super::super::super) fn constructor_argument(
        &mut self,
        key: Key,
        prior: Rc<Vec<Data>>,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let tag = Tag::Enum(key);
        let name = &self.attached.variants[&tag];
        let shape = self.shapes[name].clone();
        let check = |d: &mut Self, index: usize, v: Data| {
            if let Some(types) = d.attached.parameter_fields.get(&key) {
                return match types[index] {
                    ParameterField::Input(_) | ParameterField::Application(_) => Ok(v),
                    ParameterField::List(_) => {
                        let v = d.list_input(v);
                        if matches!(
                            v,
                            Data::Sequence(_) | Data::Columns(_) | Data::List(_) | Data::Packed(_)
                        ) {
                            Ok(v)
                        } else {
                            Err(mismatch(site))
                        }
                    }
                    ParameterField::Child => {
                        if d.all_tags(&v, |t| matches!(t, Tag::Enum(k) if k.owner == key.owner)) {
                            Ok(v)
                        } else {
                            Err(mismatch(site))
                        }
                    }
                    ParameterField::Children(entry) => {
                        d.demand_children(v, TreeFamily::Enum(key.owner), entry, site)
                    }
                    ParameterField::Optional | ParameterField::Scalar(_) => {
                        d.checked_field(v, shape.ordered[index].1.as_ref(), site, &shape)
                    }
                };
            }
            d.checked_field(v, shape.ordered[index].1.as_ref(), site, &shape)
        };
        if !shape.positional {
            let Data::Record(None, fields) = arg else {
                return Err(mismatch(site));
            };
            if fields.len() != shape.ordered.len() {
                return Err(mismatch(site));
            }
            let mut fields = Rc::unwrap_or_clone(fields);
            for (i, (k, _)) in shape.ordered.iter().enumerate() {
                let slot = fields.get_mut(k).ok_or_else(|| mismatch(site))?;
                *slot = check(self, i, std::mem::replace(slot, Data::Never(None)))?;
            }
            self.recursive_constructor(TreeFamily::Enum(key.owner), site)?;
            return Ok(tag.build(Data::Record(None, Rc::new(fields))));
        }
        let n = prior.len();
        if n >= shape.ordered.len() {
            return Err(error(site, Cause::Arity));
        }
        let value = check(self, n, arg)?;
        if shape.ordered.len() == 1 {
            self.recursive_constructor(TreeFamily::Enum(key.owner), site)?;
            return Ok(tag.build(value));
        }
        let mut items = Rc::unwrap_or_clone(prior);
        items.push(value);
        if items.len() < shape.ordered.len() {
            Ok(Data::Constructor(key, Rc::new(items)))
        } else {
            self.recursive_constructor(TreeFamily::Enum(key.owner), site)?;
            Ok(tag.build(Data::Tuple(items.into())))
        }
    }
}
