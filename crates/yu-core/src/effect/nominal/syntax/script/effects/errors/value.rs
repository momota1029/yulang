//! §4.5 and §8. An error value has a nominal tag. Its throw method
//! sends the matching operation with the original typed fields.
use super::*;

impl Catalog {
    // §5.7. A bare variant in a value binding is a constructor. The
    // same spelling in a computation, notably the argument to wrap,
    // still denotes the operation. Only its argument can add effects.
    pub(in super::super::super) fn error_binding(
        &self,
        body: &Node,
        expected: Option<&Node>,
    ) -> Check<Option<(usize, Vec<Node>)>> {
        if self.errors.families.is_empty() || body.kind() != K::OperatorChain {
            return Ok(None);
        }
        // Tuples and unit have no single inner operator chain.
        let Ok(chain) = strip(body) else {
            return Ok(None);
        };
        let nodes = chain.children().collect::<Vec<_>>();
        Ok(self.error_value(&nodes, expected)?.map(|id| (id, nodes)))
    }

    // Both the executable projection and its constraints put the
    // argument in a value position, also through parentheses.
    pub(in super::super::super) fn projected_error(
        &self,
        nodes: &[Node],
    ) -> Check<Option<(usize, Vec<Node>)>> {
        if let [group] = nodes
            && group.kind() == K::ParenthesizedExpression
            && let Ok(chain) = one(group, K::OperatorChain)
        {
            return self.error_binding(&chain, None);
        }
        Ok(self
            .error_value(nodes, None)?
            .map(|id| (id, nodes.to_vec())))
    }

    fn error_value(&self, nodes: &[Node], expected: Option<&Node>) -> Check<Option<usize>> {
        let [head, member, args @ ..] = nodes else {
            return Ok(None);
        };
        let n = args.iter().take_while(|a| a.kind() == K::PathTail).count();
        let (path, args) = args.split_at(n);
        if head.kind() != K::IdentifierExpression
            || member.kind() != K::PathTail
            || args.len() > 1
            || args.first().is_some_and(|n| {
                !matches!(
                    n.kind(),
                    K::MlArgument | K::CallTail | K::ColonApplicationTail
                )
            })
        {
            return Ok(None);
        }
        let (name, member) =
            linked::member(identifier(head)?, member.clone(), path.iter().cloned())?;
        let Some(owner) = self.error_family(&name, head) else {
            return Ok(None);
        };
        if expected.is_some_and(|ty| {
            !Self::row_name(ty)
                .is_ok_and(|(x, _)| x == "_" || self.error_family(&x, ty) == Some(owner))
        }) {
            return Ok(None);
        }
        let label = identifier(&member)?;
        if matches!(label.as_str(), "wrap" | "up") {
            return Ok(None);
        }
        self.operation(&name, &label, head)
    }

    pub(in super::super::super) fn is_error_variant(&self, id: usize) -> bool {
        self.errors.variants.contains_key(&id)
    }
    pub(in super::super::super) fn error_owner(&self, id: usize) -> &str {
        &self.errors.variants[&id].owner
    }
    pub(in super::super::super) fn error_args(nodes: &[Node]) -> &[Node] {
        let n = nodes[1..]
            .iter()
            .take_while(|a| a.kind() == K::PathTail)
            .count();
        &nodes[n + 1..]
    }
    pub(in super::super::super) fn error_input(&self, id: usize) -> Option<rows::Payload> {
        self.ops.get(id)?.input.payload()
    }
}

impl Driver<'_> {
    // The outer packet selects the actual writer. After opening it an
    // indexed read has an ordinary variant, just like a finite row.
    // Only combine constructors from the same nominal declaration.
    pub(in super::super::super) fn stored_variant(
        &mut self,
        slot: usize,
        site: &Node,
    ) -> Check<Option<Data>> {
        let Some(arms) = self.effects.closures.get(&self.effects.origin(slot)) else {
            return Ok(None);
        };
        let mut owner = None;
        for alt in arms.iter() {
            // arm.body refers to field offsets. Resolve those offsets
            // through the packing layout before looking up nested tags.
            let current = match &alt.body {
                Data::Symbol(Tag::Enum(key), _) => key.owner,
                Data::Variant(..) => {
                    let Some(id) = self.item_owner(&self.choice_template(alt, site)?) else {
                        return Ok(None);
                    };
                    id
                }
                _ => return Ok(None),
            };
            if owner.is_some_and(|id| id != current) {
                return Ok(None);
            }
            owner = Some(current);
        }
        if owner.is_none() {
            return Ok(None);
        }
        self.dispatch(slot, site, |_, v| Ok(v)).map(Some)
    }

    pub(in super::super) fn enum_owner(&self, value: &Data) -> Option<usize> {
        let first = match value {
            Data::Symbol(..) => value,
            Data::Variant(slot, _) => {
                let root = self.effects.origin(*slot);
                if self.effects.trees.contains_key(&root) {
                    return None;
                }
                &self.effects.closures.get(&root)?.first()?.body
            }
            _ => return None,
        };
        let Data::Symbol(Tag::Enum(key), _) = first else {
            return None;
        };
        let owner = key.owner;
        self.all_tags(value, |tag| matches!(tag, Tag::Enum(k) if k.owner == owner))
            .then_some(owner)
    }

    pub(in super::super::super) fn all_tags(
        &self,
        value: &Data,
        test: impl Fn(&Tag) -> bool,
    ) -> bool {
        let check = |v: &Data| matches!(v,Data::Symbol(tag,_) if test(tag));
        match value {
            Data::Variant(i, _) => self
                .effects
                .closures
                .get(&self.effects.origin(*i))
                .is_some_and(|cases| !cases.is_empty() && cases.iter().all(|v| check(&v.body))),
            _ => check(value),
        }
    }

    pub(in super::super::super) fn has_debug(&self, value: &Data) -> bool {
        match value {
            Data::Scalar(..)
            | Data::Inferred(..)
            | Data::Tuple(_)
            | Data::Sequence(_)
            | Data::Columns(_)
            | Data::Pending(_) => true,
            // The registers of a member are known only in its own arm.
            Data::Choice(_) => true,
            Data::Record(Some(name), _) => self
                .attached
                .layouts
                .get(name)
                .is_some_and(|l| l.debug.is_some()),
            _ => self.all_tags(value, |tag| !matches!(tag, Tag::Symbol(_))),
        }
    }

    // Every member of a mixed value needs its own standard debug form.
    pub(in super::super::super) fn debug(&mut self, value: &Data, site: &Node) -> Check<Data> {
        if let Data::Choice(i) = value {
            return self.dispatch(*i, site, |d, v| d.debug(&v, site));
        }
        if !self.has_debug(value) {
            return Err(missing_projection(site, "debug", None));
        }
        let text = self.render(value, site, product::Rendering::Debug)?;
        Ok(self.store(Base::Str, text))
    }

    pub(in super::super::super) fn error_constructor(
        &mut self,
        env: &mut Env,
        body: &Node,
        expected: Option<&Node>,
    ) -> Check<Data> {
        if let Some((id, nodes)) = self.effects.catalog.error_binding(body, expected)? {
            if let Some(c) = &mut self.cps {
                c.error_value(&nodes, cps::ErrorValue::Payload);
            }
            return self.construct_error(env, body, id, Catalog::error_args(&nodes));
        }
        self.expr(env, body)
    }

    pub(in super::super::super) fn error_operand(
        &mut self,
        env: &mut Env,
        nodes: &[Node],
        site: &Node,
    ) -> Check<Option<Data>> {
        let Some((id, parts)) = self.effects.catalog.projected_error(nodes)? else {
            return Ok(None);
        };
        if let Some(c) = &mut self.cps {
            c.error_value(&parts, cps::ErrorValue::Payload);
        }
        self.construct_error(env, site, id, Catalog::error_args(&parts))
            .map(Some)
    }

    fn construct_error(
        &mut self,
        env: &mut Env,
        body: &Node,
        id: usize,
        mut args: &[Node],
    ) -> Check<Data> {
        let value = if args.is_empty() && self.effects.catalog.nullary(id) {
            Data::unit()
        } else {
            self.argument(env, &mut args, body)?
        };
        if matches!(value, Data::Never(_)) {
            return Ok(value);
        }
        let arg = self.checked_payload(id, value, body)?;
        Ok(self.effects.catalog.constructor(id, arg))
    }

    pub(in super::super::super) fn throw_error(
        &mut self,
        env: &Env,
        value: Data,
        site: &Node,
    ) -> Check<Data> {
        match value {
            Data::Variant(i, origin) => {
                self.dispatch_variant(i, origin, site, |d, v| d.throw_error(env, v, site))
            }
            Data::Symbol(Tag::Error(id), arg) => self.perform(
                env,
                id,
                arg.map(Rc::unwrap_or_clone).unwrap_or_else(Data::unit),
                site,
            ),
            Data::Never(_) => Ok(value),
            _ => Err(mismatch(site)),
        }
    }

    pub(in super::super::super) fn tag_name(&self, tag: &Tag, site: &Node) -> Check<(&str, &str)> {
        Ok(match tag {
            Tag::Enum(key) => self.types.variant(*key).ok_or_else(|| mismatch(site))?,
            Tag::Ok(_) => ("result", "ok"),
            Tag::Err => ("result", "err"),
            Tag::Error(id) => {
                let v = &self.effects.catalog.errors.variants[id];
                (v.owner.as_str(), v.label.as_str())
            }
            Tag::Symbol(_) => return Err(mismatch(site)),
        })
    }

    /// The names that a shown constructor has.
    pub(super) fn shown_name(&self, tag: &Tag, site: &Node) -> Check<(&str, &str)> {
        Ok(match tag {
            Tag::Error(id) => {
                let v = &self.effects.catalog.errors.variants[id];
                (v.name.as_str(), v.label.as_str())
            }
            _ => self.tag_name(tag, site)?,
        })
    }

    /// The error that the head of a written type names, and the number
    /// of nodes that its path takes.
    pub(in super::super::super) fn written_error(&self, ty: &Node) -> Option<(&str, usize)> {
        let (name, _) = Catalog::row_name(ty).ok()?;
        let owner = self.effects.catalog.error_family(&name, ty)?;
        let path = ty.children().filter(|n| n.kind() == K::TypePathTail);
        Some((owner, path.count()))
    }

    pub(in super::super::super) fn check_tag_type(
        &mut self,
        value: Data,
        ty: &Node,
        site: &Node,
        header: bool,
    ) -> Check<Data> {
        if let Some(tags) = super::super::super::symbols::annotation(ty) {
            return self.expect_symbol(value, &tags, site);
        }
        let qualified = self.qualified_standard_enum(ty);
        let (name, resolved, length) = if let Some((owner, length)) = qualified {
            (self.types.enum_name(owner).to_owned(), Some(owner), length)
        } else {
            let (resolved, length) = self.annotated_enum(ty).unzip();
            let name = identifier(ty)?;
            match self.written_error(ty) {
                Some((owner, length)) if resolved.is_none() => (owner.to_owned(), None, length),
                _ => (name, resolved, length.unwrap_or(0)),
            }
        };
        let valid = if qualified.is_some() || resolved != self.types.owner(&name) {
            // In addition to ordinary enum keys, error handlers produce
            // dedicated tags for the installed result family.
            self.all_tags(&value, |tag| match tag {
                Tag::Enum(key) => Some(key.owner) == resolved,
                Tag::Ok(_) | Tag::Err => qualified.is_some() && name == "result",
                _ => false,
            })
        } else {
            self.matches_type(&value, &name)
        };
        if !valid {
            return Err(value.incompatible(site, &name));
        }
        let prefix = usize::from(rows::annotation(ty).is_some()) + length;
        let args = ty
            .children()
            .skip(prefix)
            .map(|arg| {
                if arg.kind() != K::TypeApplyArgument {
                    return Err(unsupported(&arg));
                }
                one(&arg, K::TypeExpression)
            })
            .collect::<Check<Vec<_>>>()?;
        let arity = if let Some(owner) = resolved {
            self.types.layout(owner).0
        } else if name == "result" {
            2
        } else {
            let head = self.effects.catalog.error_head(&name);
            head.ok_or_else(|| mismatch(site))?.1
        };
        if args.len() != arity {
            return Err(error(ty, Cause::Arity));
        }
        if args.is_empty() {
            return Ok(value);
        }
        // A packed child refers to this same family. Inspect each
        // constructor once, without recursively expanding that child.
        let packed = matches!(&value, Data::Variant(i, _) if self.effects.trees.contains_key(&self.effects.origin(*i)));
        let open = header.then(|| self.open_enum_parameter(ty)).flatten();
        let check = |d: &mut Self, v: Data| {
            let Data::Symbol(tag, payload) = v else {
                return Err(mismatch(site));
            };
            let index = match &tag {
                Tag::Ok(source) => {
                    // A successful wrap still has a particular error family (§5.7).
                    // Resolve its written type at the annotation, not at the call
                    // or by comparing its short spelling with the stored owner.
                    if let Some(source) = source {
                        let error = &args[1];
                        let hole = error.first_child().is_none()
                            && identifier(error).as_deref() == Ok("_");
                        let same = d.written_error(error).is_some_and(|(owner, path)| {
                            owner == source
                                && error.children().count() == path
                                && d.effects
                                    .catalog
                                    .error_head(owner)
                                    .is_some_and(|(_, arity)| arity == 0)
                        });
                        if !hole && !same {
                            return Err(mismatch(site));
                        }
                    }
                    Some(0)
                }
                Tag::Err => Some(1),
                Tag::Enum(key) if d.attached.parameter_fields.contains_key(key) => {
                    let arg = payload.ok_or_else(|| error(site, Cause::Arity))?;
                    return d.check_product_parameters(
                        *key,
                        Rc::unwrap_or_clone(arg),
                        &args,
                        ty,
                        packed,
                        site,
                    );
                }
                Tag::Enum(key) => d.types.layout(key.owner).1[key.tag],
                Tag::Error(id) => match d.effects.catalog.ops[*id].input {
                    Ty::Param(i) => Some(i),
                    _ => None,
                },
                Tag::Symbol(_) => return Err(mismatch(site)),
            };
            if let Some(i) = index {
                let x = payload.ok_or_else(|| error(site, Cause::Arity))?;
                if identifier(&args[i]).is_ok_and(|n| n == "_") {
                    return Ok(Data::Symbol(tag, Some(x)));
                }
                let named = matches!(&tag, Tag::Enum(key) if open.as_ref().is_some_and(|(owner, _)| key.owner == *owner));
                Ok(tag.build(d.expect_in(Rc::unwrap_or_clone(x), &args[i], site, named)?))
            } else {
                Ok(Data::Symbol(tag, payload))
            }
        };
        match value {
            Data::Variant(i, ref origin) if packed => {
                self.dispatch_variant(i, origin.clone(), site, |d, v| {
                    check(d, v).map(|_| Data::unit())
                })?;
                Ok(value)
            }
            Data::Variant(i, origin) => self.dispatch_variant(i, origin, site, check),
            _ => check(self, value),
        }
    }

    pub(in super::super::super) fn matches_type(&self, arg: &Data, name: &str) -> bool {
        self.all_tags(arg, |tag| match tag {
            Tag::Enum(key) => self.types.owner(name) == Some(key.owner),
            Tag::Ok(_) | Tag::Err => name == "result",
            Tag::Error(id) => self.effects.catalog.errors.variants[id].owner == name,
            Tag::Symbol(_) => false,
        })
    }

    pub(in super::super::super) fn nominal_case(
        &mut self,
        env: &Env,
        tag: Tag,
        payload: Option<Rc<Data>>,
        arms: &Node,
        site: &Node,
    ) -> Check<Data> {
        if matches!(tag, Tag::Enum(key) if self.types.product_patterns(key.owner) || self.attached.variants.contains_key(&tag))
            || super::super::super::patterns::tested_payload(arms)
        {
            return self.product_case(env, tag, payload, arms, site);
        }
        let (owner, label) = self.tag_name(&tag, site)?;
        let mut guarded = Vec::new();
        let mut selected = None;
        let mut covered = std::collections::HashSet::new();
        let mut wild = false;
        for arm in arms.children().filter(|a| a.kind() == K::CaseArm) {
            let (pat, guard, body) = control::case_arm(&arm)?;
            // This is ordinary case dispatch, not a handler's operation
            // arm. Only peel complete, comma-free pattern groups.
            let inner = crate::effect::nominal::syntax::branch::decision::pattern::ungroup(&pat);
            let mut fields = inner.children().peekable();
            let head = fields
                .next()
                .filter(|n| n.kind() == K::IdentifierPattern)
                .ok_or_else(|| unsupported(&pat))?;
            let first = identifier(&head)?;
            let mut next = fields.next();
            let key = if let Some(path) = next.as_ref().filter(|n| n.kind() == K::PatternPathTail) {
                let (family, last) = linked::member(
                    first,
                    path.clone(),
                    std::iter::from_fn(|| fields.next_if(|n| n.kind() == K::PatternPathTail)),
                )?;
                let same = if let Tag::Enum(key) = &tag {
                    self.types_at(&head).owner(&family) == Some(key.owner)
                } else if owner == "result" {
                    family == owner
                } else {
                    self.effects.catalog.error_family(&family, &head) == Some(owner)
                };
                if !same {
                    return Err(error(&pat, Cause::WrongEnum));
                }
                let key = identifier(&last)?;
                next = fields.next();
                key
            } else if first == "_" && next.is_none() {
                wild |= guard.is_none();
                if selected.is_none() {
                    if let Some(test) = guard {
                        guarded.push((None, test, body));
                    } else {
                        selected = Some((None, body));
                    }
                }
                continue;
            } else if matches!(tag, Tag::Enum(_) | Tag::Ok(_) | Tag::Err) {
                // A wrap specializes the representation of the installed result;
                // a bare arm still uses the constructors opened at that arm.
                let expected = match &tag {
                    Tag::Enum(key) => Some(key.owner),
                    _ => self.lib.exports.owner("result"),
                };
                let Some(resolved) = self.types_at(&head).resolve(&head, None)? else {
                    // §3b.2. A bare name that was not opened binds the
                    // entire value. Use the matrix path to share that
                    // binding with its guard and body.
                    if next.is_none() && !matches!(first.as_str(), "true" | "false") {
                        return self.product_case(env, tag, payload, arms, site);
                    }
                    return Err(error(&head, Cause::Unknown(first)));
                };
                if Some(resolved.owner) != expected {
                    return Err(error(&head, Cause::WrongEnum));
                }
                first
            } else {
                return Err(error(&head, Cause::Unknown(first)));
            };
            let arg = next.as_ref().map(|n| one(n, K::Pattern)).transpose()?;
            let takes = if let Tag::Enum(id) = &tag {
                self.types.unary(
                    self.types
                        .constructor(id.owner, &key)
                        .ok_or_else(|| error(&pat, Cause::Unknown(key.clone())))?,
                )
            } else if owner == "result" {
                if !matches!(key.as_str(), "ok" | "err") {
                    return Err(error(&pat, Cause::Unknown(key)));
                }
                true
            } else {
                let id = self
                    .effects
                    .catalog
                    .error_variant(owner, &key)
                    .ok_or_else(|| error(&pat, Cause::Unknown(key.clone())))?;
                !self.effects.catalog.nullary(id)
            };
            if fields.next().is_some() || takes != arg.is_some() {
                return Err(error(&pat, Cause::Arity));
            }
            if let Some(test) = guard {
                if key == label && selected.is_none() {
                    guarded.push((arg, test, body));
                }
                continue;
            }
            if key == label && selected.is_none() {
                selected = Some((arg, body));
            }
            covered.insert(key);
        }
        let count = if let Tag::Enum(key) = &tag {
            self.types.count(key.owner)
        } else if owner == "result" {
            2
        } else {
            self.effects.catalog.errors.families[owner].direct.len()
        };
        if !wild && covered.len() != count {
            return Err(error(site, Cause::NonExhaustiveCase));
        }
        // Constructor arguments may themselves fail to match. With
        // an unconditional fallback the usual ordered matcher can test
        // every payload before committing to any arm.
        if super::super::super::patterns::nested_arms(self, arms) {
            if wild {
                return self.caller_case(env, Data::Symbol(tag, payload), arms, true);
            }
            return self.product_case(env, tag, payload, arms, site);
        }
        let fallback = selected.ok_or_else(|| error(site, Cause::NonExhaustiveCase))?;
        self.tag_arms(env, payload, guarded, fallback, None, site)
    }
}

impl Catalog {
    pub(in super::super::super) fn nullary(&self, id: usize) -> bool {
        matches!(self.ops[id].payload, Payload::Empty)
    }
}
