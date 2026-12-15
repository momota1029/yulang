//! §4.5 and §8. An error value has a nominal tag. Its throw method
//! sends the matching operation with the original typed fields.
use super::super::super::product;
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
        if !self.errors.families.contains_key(&name)
            || expected.is_some_and(|ty| !identifier(ty).is_ok_and(|x| x == name || x == "_"))
        {
            return Ok(None);
        }
        let label = identifier(&member)?;
        if matches!(label.as_str(), "wrap" | "up") {
            return Ok(None);
        }
        self.operation(&name, &label, head)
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

    pub(in super::super::super) fn error_constructor(
        &mut self,
        env: &mut Env,
        body: &Node,
        expected: Option<&Node>,
    ) -> Check<Data> {
        if let Some((id, nodes)) = self.effects.catalog.error_binding(body, expected)? {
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
        if let [group] = nodes
            && group.kind() == K::ParenthesizedExpression
            && let Ok(chain) = one(group, K::OperatorChain)
        {
            let inner = strip(&chain)?;
            return self.error_operand(env, &inner.children().collect::<Vec<_>>(), &inner);
        }
        let Some(id) = self.effects.catalog.error_value(nodes, None)? else {
            return Ok(None);
        };
        self.construct_error(env, site, id, Catalog::error_args(nodes))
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

    // Y2 type_format::Rendered::has_bare_space. Only an ungrouped
    // application (or a named record) exposes a space to its parent.
    // Keep the pending constructor names through a dynamic choice: a
    // nullary arm and a unary arm may need different delimiters.
    fn show_argument(
        &mut self,
        value: &Data,
        site: &Node,
        parents: &mut Vec<String>,
    ) -> Check<Expr> {
        match value {
            Data::Variant(i, origin) => {
                let rendered = self.dispatch_variant(*i, origin.clone(), site, |d, v| {
                    let e = d.show_argument(&v, site, parents)?;
                    Ok(d.store(Base::Str, e))
                })?;
                return rendered.require(Base::Str, site);
            }
            Data::Symbol(tag @ (Tag::Enum(_) | Tag::Ok(_) | Tag::Err), Some(arg)) => {
                parents.push(self.constructor_name(tag, site)?);
                let result = self.show_argument(arg, site, parents);
                parents.pop();
                return result;
            }
            _ => {}
        }
        let content = self.render(value, site, true)?;
        // A space introduces a bare application. Parentheses make it
        // atomic again, so each intervening constructor flips the bit.
        let leaf_space = matches!(value, Data::Record(Some(_), _));
        let mut closing = 0;
        let mut prefix = String::new();
        for (i, name) in parents.iter().enumerate() {
            prefix.push_str(name);
            let inner = parents.len() - i - 1;
            if leaf_space ^ !inner.is_multiple_of(2) {
                closing += 1;
                prefix.push('(');
            } else {
                prefix.push(' ');
            }
        }
        let result = product::append(product::text(&prefix), content);
        Ok(if closing == 0 {
            result
        } else {
            product::append(result, product::text(&")".repeat(closing)))
        })
    }

    fn tag_name(&self, tag: &Tag, site: &Node) -> Check<(&str, &str)> {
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

    fn constructor_name(&self, tag: &Tag, site: &Node) -> Check<String> {
        let (owner, label) = self.tag_name(tag, site)?;
        if let Tag::Enum(key) = tag
            && !self.types.unary(*key)
        {
            return Err(error(site, Cause::Arity));
        }
        Ok(format!("{owner}::{label}"))
    }

    pub(in super::super::super) fn show_tag(
        &mut self,
        tag: &Tag,
        arg: Option<&Data>,
        site: &Node,
        debug: bool,
    ) -> Check<Expr> {
        if debug
            && let Some(arg) = arg
            && matches!(tag, Tag::Enum(_) | Tag::Ok(_) | Tag::Err)
        {
            let name = self.constructor_name(tag, site)?;
            return self.show_argument(arg, site, &mut vec![name]);
        }
        if matches!(tag, Tag::Symbol(_)) {
            return Err(unsupported(site));
        }
        let (owner, label) = self.tag_name(tag, site)?;
        if let Tag::Enum(key) = tag
            && self.types.unary(*key) != arg.is_some()
        {
            return Err(error(site, Cause::Arity));
        }
        let from = matches!(tag, Tag::Error(op) if self.effects.catalog.is_link(*op));
        let name = if debug {
            format!("{owner}::{label}")
        } else {
            label.to_owned()
        };
        let Some(arg) = arg else {
            return Ok(product::text(&name));
        };
        let content = if let (Tag::Error(op), Data::Record(_, fields)) = (tag, arg) {
            let Payload::Record(types) = &self.effects.catalog.ops[*op].payload else {
                return Err(mismatch(site));
            };
            let mut parts = vec![product::text("{")];
            for (i, (field, _)) in types.clone().iter().enumerate() {
                if i > 0 {
                    parts.push(product::text(", "));
                }
                parts.push(product::text(&format!("{field}: ")));
                parts.push(self.render(&fields[field], site, debug)?);
            }
            parts.push(product::text("}"));
            product::join(parts.into_iter())
        } else {
            self.render(arg, site, debug)?
        };
        if !debug && from {
            return Ok(content);
        }
        if matches!(tag, Tag::Enum(_)) {
            return Ok(product::append(product::text(&(name + " ")), content));
        }
        if matches!(arg, Data::Tuple(_)) {
            return Ok(product::append(product::text(&name), content));
        }
        if debug || matches!(tag, Tag::Ok(_) | Tag::Err) {
            Ok(product::join(
                vec![
                    product::text(&format!("{name}(")),
                    content,
                    product::text(")"),
                ]
                .into_iter(),
            ))
        } else {
            Ok(product::append(
                product::text(&format!("{name}: ")),
                content,
            ))
        }
    }

    pub(in super::super::super) fn check_tag_type(
        &mut self,
        value: Data,
        ty: &Node,
        site: &Node,
    ) -> Check<Data> {
        let name = identifier(ty)?;
        if !self.matches_type(&value, &name) {
            return Err(mismatch(site));
        }
        let args = ty
            .children()
            .map(|arg| {
                if arg.kind() != K::TypeApplyArgument {
                    return Err(unsupported(&arg));
                }
                one(&arg, K::TypeExpression)
            })
            .collect::<Check<Vec<_>>>()?;
        let arity = if let Some(owner) = self.types.owner(&name) {
            self.types.layout(owner).0
        } else if name == "result" {
            2
        } else {
            self.effects
                .catalog
                .arity(&name)
                .ok_or_else(|| mismatch(site))?
        };
        if args.len() != arity {
            return Err(error(ty, Cause::Arity));
        }
        if args.is_empty() {
            return Ok(value);
        }
        let check = |d: &mut Self, v: Data| {
            let Data::Symbol(tag, payload) = v else {
                return Err(mismatch(site));
            };
            let index = match &tag {
                Tag::Ok(source) => {
                    if let Some(source) = source
                        && !identifier(&args[1]).is_ok_and(|x| x == "_" || x == *source)
                    {
                        return Err(mismatch(site));
                    }
                    Some(0)
                }
                Tag::Err => Some(1),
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
                Ok(tag.build(d.expect(Rc::unwrap_or_clone(x), &args[i], site)?))
            } else {
                Ok(Data::Symbol(tag, payload))
            }
        };
        match value {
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
        let (owner, label) = self.tag_name(&tag, site)?;
        let mut guarded = Vec::new();
        let mut selected = None;
        let mut covered = std::collections::HashSet::new();
        let mut wild = false;
        for arm in arms.children().filter(|a| a.kind() == K::CaseArm) {
            let (pat, guard, body) = control::case_arm(&arm)?;
            let mut fields = pat.children().peekable();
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
                if family != owner {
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
            } else if let Tag::Enum(key) = &tag {
                let resolved = self
                    .types_at(&head)
                    .resolve(&head, None)?
                    .ok_or_else(|| error(&head, Cause::Unknown(first.clone())))?;
                if resolved.owner != key.owner {
                    return Err(error(&head, Cause::WrongEnum));
                }
                first
            } else if owner == "result" {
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
                    .operation(owner, &key, &pat)?
                    .ok_or_else(|| mismatch(&pat))?;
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
        let fallback = selected.ok_or_else(|| error(site, Cause::NonExhaustiveCase))?;
        self.tag_arms(env, payload, guarded, fallback, site)
    }
}

impl Catalog {
    pub(in super::super::super) fn nullary(&self, id: usize) -> bool {
        matches!(self.ops[id].payload, Payload::Empty)
    }
}
