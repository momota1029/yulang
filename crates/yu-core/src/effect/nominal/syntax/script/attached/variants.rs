//! Constructor payloads are products. The dictionary for an alternative
//! uses the same projections, comparisons and checks as a struct. The
//! family exposes no projections common to all its alternatives.
use super::*;
mod parameters;
pub(in super::super) use parameters::ParameterField;

impl Driver<'_> {
    // The name of the family qualifies the layouts of its alternatives.
    pub(in super::super) fn declare_variants(&mut self, node: &Node, name: String) -> Check<()> {
        let family = |d: &Self| {
            let owner = d.types_at(node).owner(&identifier(node)?);
            owner.ok_or_else(|| unsupported(node))
        };
        if node
            .children()
            .any(|n| n.kind() == K::DeclarationTypeParameterList)
        {
            if let Some(clause) = node.children().find(|n| n.kind() == K::DerivesClause) {
                return Err(unsupported(&clause));
            }
            if node.kind() == K::EnumDeclaration {
                self.declare_products(family(self)?, &name, node)?;
            }
            return Ok(());
        }
        let enumeration = node.kind() == K::EnumDeclaration;
        if !node.children().any(|n| {
            n.kind() == K::DerivesClause
                || (n.kind() == K::EnumVariant && n.first_child().is_some())
        }) {
            return Ok(());
        }
        for variant in node.children().filter(|n| n.kind() == K::EnumVariant) {
            let label = identifier(&variant)?;
            let tag = if enumeration {
                let owner = family(self)?;
                Tag::Enum(
                    self.types
                        .constructor(owner, &label)
                        .ok_or_else(|| unsupported(&variant))?,
                )
            } else {
                Tag::Error(
                    self.effects
                        .catalog
                        .error_variant(&name, &label)
                        .ok_or_else(|| unsupported(&variant))?,
                )
            };
            let key = format!("{name}::{label}");
            let shape = Rc::new(Shape::read_as(self, &variant, &variant)?);
            // A closed enum declaration has written payload types even
            // when no constructor is used. Resolve their ordinary names
            // at the original field nodes, before installing the shape.
            // Positional payload nodes are individual atoms here, not
            // complete signature components. Only resolve their names.
            // Parameterized enum payloads and errors use their own checks.
            if enumeration {
                // The positional surface may represent an applied type
                // as several separate payload nodes (e.g. c list t).
                // Keep checking their names, but do not infer saturation
                // from these root nodes. Named fields and actual nested
                // type positions do not have this ambiguity.
                self.check_ordinary_signature_names(
                    shape.ordered.iter().filter_map(|(_, ty)| ty.as_ref()),
                    !shape.positional,
                )?;
            }
            self.attached.register_shape(&key, &shape);
            self.attached.derive(&key, &shape, node)?;
            self.shapes.insert(key.clone(), shape);
            if !self.attached.sums.contains_key(&name) {
                let mut family = (*self.attached.layouts[&key]).clone();
                family.fields = None;
                family.positional = false;
                family.equality_needs = family.equality.as_ref().map(|_| Vec::new());
                self.attached.sums.insert(name.clone(), Arc::new(family));
            }
            self.attached.variants.insert(tag, key);
        }
        Ok(())
    }

    // In a value context a derived member consumes the error constructor.
    // Outside these contexts the same syntax still denotes a throw.
    pub(in super::super) fn derived_error(
        &self,
        nodes: &[Node],
        member: &str,
    ) -> Option<(Tag, Vec<Node>)> {
        if self.attached.sums.is_empty() {
            return None;
        }
        if let [group] = nodes
            && group.kind() == K::ParenthesizedExpression
        {
            let inner =
                super::super::super::expressions::strip(&one(group, K::OperatorChain).ok()?)
                    .ok()?;
            return self.derived_error(&inner.children().collect::<Vec<_>>(), member);
        }
        let [head, tail, args @ ..] = nodes else {
            return None;
        };
        let length = args.iter().take_while(|n| n.kind() == K::PathTail).count();
        let (path, args) = args.split_at(length);
        if head.kind() != K::IdentifierExpression
            || tail.kind() != K::PathTail
            || !args.iter().all(|n| {
                matches!(
                    n.kind(),
                    K::MlArgument | K::ColonApplicationTail | K::CallTail
                )
            })
        {
            return None;
        }
        let owner = identifier(head).ok()?;
        let (owner, label) = linked::member(owner, tail.clone(), path.iter().cloned()).ok()?;
        let catalog = &self.effects.catalog;
        let owner = catalog.error_family(&owner, head)?;
        let layout = self.attached.sums.get(owner)?;
        if !match member {
            "eq" => layout.equality.is_some(),
            "debug" => layout.debug.is_some(),
            _ => false,
        } {
            return None;
        }
        let tag = Tag::Error(catalog.error_variant(owner, &identifier(&label).ok()?)?);
        self.attached.variants.get(&tag)?;
        Some((tag, args.to_vec()))
    }

    pub(in super::super) fn construct_shape(
        &mut self,
        env: &mut Env,
        key: String,
        args: &mut &[Node],
        site: &Node,
    ) -> Check<Data> {
        if !self.bundled.visible(&key, site) {
            return Err(error(site, Cause::Unknown(key)));
        }
        let shape = self.shapes[&key].clone();
        if let Some(layout) = self.attached.layouts.get(&key)
            && layout.recursive
            && let [arg] = *args
        {
            self.recursive_constructor(TreeFamily::Struct(layout.id), arg)?;
        }
        let site = args
            .first()
            .filter(|arg| self.decisions.field_checks.contains(arg))
            .unwrap_or(site);
        let record = if shape.positional
            || shape.ordered.is_empty()
                && !args.first().is_some_and(|n| {
                    matches!(
                        n.kind(),
                        K::MlArgument | K::CallTail | K::ColonApplicationTail
                    )
                }) {
            let mut fields = Fields::new();
            for ((name, _), arg) in shape.ordered.iter().zip(shape.positional_args(args, site)?) {
                fields.insert(name.clone(), self.argument_value(env, arg)?);
            }
            Data::Record(None, Rc::new(fields))
        } else {
            self.argument(env, args, site)?
        };
        // A trailing application demands an arrow from the nominal result
        // independently of the payload constraint. Variant payload layouts
        // are internal products, not the type of the constructed value.
        if args.first().is_some_and(|tail| {
            matches!(
                tail.kind(),
                K::MlArgument | K::CallTail | K::ColonApplicationTail
            )
        }) && !self.attached.variants.values().any(|layout| layout == &key)
        {
            return self
                .construct(key.clone(), record, site)
                .map_err(|mut issue| {
                    if let Some(payload) = issue.shape.take() {
                        issue.shape = Some(Box::new(ShapeMismatch {
                            actual: key,
                            required: "function".into(),
                            related: Some(payload),
                        }));
                    }
                    issue
                });
        }
        self.construct(key, record, site)
    }

    pub(in super::super) fn construct_variant(
        &mut self,
        env: &mut Env,
        tag: Tag,
        args: &mut &[Node],
        site: &Node,
    ) -> Check<Data> {
        let key = self.attached.variants[&tag].clone();
        let shape = self.shapes[&key].clone();
        if shape.ordered.is_empty() {
            if matches!(tag, Tag::Error(_)) && !args.is_empty() {
                if !matches!(*args,[call] if call.kind()==K::CallTail && call.first_child().is_none())
                {
                    return Err(error(site, Cause::Arity));
                }
                *args = &[];
            }
            return Ok(Data::Symbol(tag, None));
        }
        if let Tag::Enum(k) = tag
            && (self.attached.parameter_fields.contains_key(&k) || shape.partial(args))
        {
            if !self.bundled.visible(&key, site) {
                return Err(error(site, Cause::Unknown(key)));
            }
            return Ok(Data::Constructor(k, Rc::default()));
        }
        let Data::Record(_, fields) = self.construct_shape(env, key, args, site)? else {
            return Err(mismatch(site));
        };
        if matches!(tag, Tag::Error(_)) && !args.is_empty() {
            return Err(error(site, Cause::Arity));
        }
        let arg = if shape.positional {
            if let [(label, _)] = shape.ordered.as_slice() {
                fields[label].clone()
            } else {
                Data::Tuple(
                    shape
                        .ordered
                        .iter()
                        .map(|(k, _)| fields[k].clone())
                        .collect(),
                )
            }
        } else {
            Data::Record(None, fields)
        };
        Ok(tag.build(arg))
    }

    pub(in super::super) fn equal_variants(
        &mut self,
        l: Data,
        r: Data,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Variant(i, origin) = l {
            return self
                .dispatch_variant(i, origin, site, |d, v| d.equal_variants(v, r.clone(), site));
        }
        if let Data::Variant(i, origin) = r {
            return self
                .dispatch_variant(i, origin, site, |d, v| d.equal_variants(l.clone(), v, site));
        }
        let (Data::Symbol(left, a), Data::Symbol(right, b)) = (l, r) else {
            return Err(mismatch(site));
        };
        if let (Tag::Enum(x), Tag::Enum(y)) = (&left, &right)
            && let Some([just, nil]) = self.lib.option_tags()
            && x.owner == just.owner
            && y.owner == just.owner
        {
            return match (a, b) {
                (None, None) if *x == nil && *y == nil => Ok(Data::literal(Value::Bit(true))),
                (Some(a), Some(b)) if *x == just && *y == just => {
                    self.equal_element(Rc::unwrap_or_clone(a), Rc::unwrap_or_clone(b), site)
                }
                _ if x != y => Ok(Data::literal(Value::Bit(false))),
                _ => Err(mismatch(site)),
            };
        }
        let key = self
            .attached
            .variants
            .get(&left)
            .ok_or_else(|| mismatch(site))?;
        let body = self
            .attached
            .equalities
            .get(key)
            .cloned()
            .ok_or_else(|| mismatch(site))?;
        // Enums of two modules can have the same name.
        if self.tag_name(&left, site)?.0 != self.tag_name(&right, site)?.0
            || matches!((&left, &right), (Tag::Enum(l), Tag::Enum(r)) if l.owner != r.owner)
        {
            return Err(mismatch(site));
        }
        if left != right {
            return Ok(Data::literal(Value::Bit(false)));
        }
        if let Some(c) = &mut self.cps {
            c.equal_tag(key, &body.expr);
        }
        let shape = &self.shapes[key];
        let packet = |value: Option<Rc<Data>>| -> Check<Data> {
            let fields = match value.as_deref() {
                None if shape.ordered.is_empty() => Rc::default(),
                Some(Data::Record(None, fields)) if !shape.positional => fields.clone(),
                Some(v) if shape.ordered.len() == 1 => {
                    Rc::new(HashMap::from([(shape.ordered[0].0.clone(), v.clone())]))
                }
                Some(Data::Tuple(items)) if items.len() == shape.ordered.len() => Rc::new(
                    shape
                        .ordered
                        .iter()
                        .zip(items.iter())
                        .map(|((k, _), v)| (k.clone(), v.clone()))
                        .collect(),
                ),
                _ => return Err(error(site, Cause::Arity)),
            };
            Ok(Data::Record(None, fields))
        };
        self.apply_equality(&body, packet(a)?, packet(b)?)
    }
}

impl Shape {
    pub(in super::super) fn partial(&self, args: &[Node]) -> bool {
        if self.ordered.is_empty() {
            return false;
        }
        let Some(first) = args.first() else {
            return true;
        };
        if !self.positional {
            return false;
        }
        let supplied = if first.kind() == K::CallTail {
            first.children().count()
        } else {
            args.iter()
                .take(self.ordered.len())
                .take_while(|n| matches!(n.kind(), K::MlArgument | K::ColonApplicationTail))
                .count()
        };
        supplied < self.ordered.len()
    }

    pub(in super::super) fn positional_args(
        &self,
        args: &mut &[Node],
        site: &Node,
    ) -> Check<Vec<Node>> {
        let n = self.ordered.len();
        if n > 0
            && let Some((call, rest)) = args.split_first()
            && call.kind() == K::CallTail
        {
            let call = apply::Arguments::read(call)?;
            if call.named_end != 0 || call.items.len() != n {
                return Err(error(site, Cause::Arity));
            }
            *args = rest;
            return Ok(call.items.into_iter().map(|(_, arg)| arg).collect());
        }
        let Some((fields, rest)) = args.split_at_checked(n) else {
            return Err(error(site, Cause::Arity));
        };
        *args = rest;
        fields
            .iter()
            .map(|arg| {
                if !matches!(arg.kind(), K::MlArgument | K::ColonApplicationTail) {
                    return Err(error(arg, Cause::Arity));
                }
                single(arg)
            })
            .collect()
    }
}
