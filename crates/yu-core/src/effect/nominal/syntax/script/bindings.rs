use super::super::children;
use super::*;

pub(super) struct Definition {
    pub entry: Option<usize>,
    pub params: Vec<Node>,
    pub body: Node,
    pub receiver: Option<String>,
    pub result: Option<Node>,
}

impl Driver<'_> {
    pub(super) fn declare(&mut self, node: &Node) -> Check<()> {
        match node.kind() {
            K::UseDeclaration => {
                let parts = super::super::declarations::glob(node)?;
                if parts == "std::control::junction" {
                    self.load_junction()?;
                } else if !matches!(parts.as_str(), "std" | "std::control::flow") {
                    return Err(unsupported(node));
                }
            }
            K::BindingStatement => {
                let (key, v) = self.binding(&mut Env::default(), node, None)?;
                self.globals.insert(key, v);
            }
            K::StructDeclaration => {
                let name = identifier(node)?;
                let shape = Rc::new(attached::Shape::read(node)?);
                if self.shapes.insert(name.clone(), shape.clone()).is_some() {
                    return Err(error(node, Cause::Duplicate(name)));
                }
                for companion in node
                    .children()
                    .filter(|n| n.kind() == K::DeclarationCompanion)
                {
                    for stmt in single(&companion)?
                        .children()
                        .filter(|n| n.kind() == K::Statement)
                    {
                        let item = single(&stmt)?;
                        match item.kind() {
                            K::BindingStatement => self.method(&item, &name)?,
                            K::ImplDeclaration => self.attached.attach(&name, &shape, &item)?,
                            _ => return Err(unsupported(&item)),
                        }
                    }
                }
            }
            K::CastDeclaration => {
                let [pat, target, body] =
                    children(node, [K::CastPattern, K::CastTarget, K::CastBody])?;
                let [p, ty] = children(
                    &one(&pat, K::Pattern)?,
                    [K::IdentifierPattern, K::PatternTypeAnnotation],
                )?;
                let pair = (
                    identifier(&one(&ty, K::TypeExpression)?)?,
                    identifier(&one(&target, K::TypeExpression)?)?,
                );
                if self
                    .casts
                    .insert(pair, (identifier(&p)?, single(&body)?))
                    .is_some()
                {
                    return Err(error(&target, Cause::InvalidConstruction));
                }
            }
            _ => return Err(unsupported(node)),
        }
        Ok(())
    }

    pub(super) fn method(&mut self, binding: &Node, name: &str) -> Check<()> {
        let (method, def) = self.binding(&mut Env::default(), binding, Some(name))?;
        let Data::Function(f) = def else {
            return Err(unsupported(binding));
        };
        if self
            .methods
            .insert((name.to_string(), method.clone()), f)
            .is_some()
        {
            return Err(error(binding, Cause::Duplicate(method)));
        }
        Ok(())
    }

    pub(super) fn binding(
        &mut self,
        env: &mut Env,
        node: &Node,
        owner: Option<&str>,
    ) -> Check<(String, Data)> {
        let [head, body] = children(node, [K::BindingHeader, K::BindingBody])?;
        let pattern = one(&head, K::Pattern)?;
        let mut parts = pattern.children().peekable();
        let id = parts
            .next()
            .filter(|n| n.kind() == K::IdentifierPattern)
            .ok_or_else(|| unsupported(&pattern))?;
        let mut name = match tokens(&id).next() {
            Some(t) if t.kind() == K::SigilIdentifier && t.text().starts_with('$') => {
                t.text().to_owned()
            }
            _ => identifier(&id)?,
        };
        let receiver = if owner.is_some() {
            let field = parts
                .next()
                .filter(|n| n.kind() == K::PatternFieldTail)
                .ok_or_else(|| unsupported(&pattern))?;
            Some(std::mem::replace(&mut name, identifier(&field)?))
        } else {
            None
        };
        let mut params = Vec::new();
        let mut result = None;
        for part in parts {
            match part.kind() {
                K::PatternCallTail if part.children().next().is_none() => params.push(part),
                K::PatternCallTail | K::PatternMlApplicationTail => params.extend(part.children()),
                K::PatternTypeAnnotation => result = Some(one(&part, K::TypeExpression)?),
                _ => return Err(unsupported(&part)),
            }
        }
        let body = single(&body)?;
        let v = if receiver.is_some() || !params.is_empty() {
            if tokens(&id).count() != 1 {
                return Err(unsupported(&id));
            }
            let entry = self.library.entry(&name, &body);
            Data::Function(Rc::new(Definition {
                entry,
                params,
                body,
                receiver,
                result,
            }))
        } else {
            let mut v = self.expr(env, &body)?;
            if let Some(t) = result {
                v = self.expect(v, &t, &body)?;
            }
            if name.starts_with('$') {
                v = Data::Cell(Rc::new(self.snapshot(&v, &id)?));
            }
            v
        };
        Ok((name, v))
    }

    pub(super) fn call(
        &mut self,
        caller: &Env,
        f: &Definition,
        receiver: Option<Data>,
        args: Vec<Data>,
        site: &Node,
    ) -> Check<Data> {
        if f.params.len() != args.len() {
            return Err(error(site, Cause::Arity));
        }
        if let Some(entry) = f.entry
            && let [Data::Scalar(_, e) | Data::Inferred(e)] = args.as_slice()
        {
            return Ok(self.inferred(Expr::Call(entry, Box::new(e.clone()))));
        }
        let mut local = caller.handlers();
        if let (Some(name), Some(v)) = (&f.receiver, receiver) {
            local.insert(name.clone(), v);
        }
        for (param, x) in f.params.iter().zip(args) {
            if param.kind() == K::PatternCallTail {
                if !matches!(x,Data::Tuple(ref t) if t.is_empty()) {
                    return Err(mismatch(site));
                }
            } else {
                self.bind(&mut local, param, x, site)?;
            }
        }
        let v = self
            .call_body(&mut local, &f.body)
            .map_err(|mut diagnostic| {
                // Imported definitions live in a different source buffer. Keep
                // their cause, but report the offending use in this source.
                if f.body.ancestors().last() != site.ancestors().last() {
                    diagnostic.range = site.text_range().into();
                }
                diagnostic
            })?;
        match &f.result {
            Some(t) => self.expect(v, t, site),
            None => Ok(v),
        }
    }

    pub(super) fn call_body(&mut self, local: &mut Env, body: &Node) -> Check<Data> {
        if self.depth >= 64 {
            return Err(unsupported(body));
        }
        self.depth += 1;
        let result = self.expr(local, body);
        self.depth -= 1;
        result
    }

    pub(super) fn block(&mut self, env: &mut Env, site: &Node) -> Check<Data> {
        let mut local = env.clone();
        let mut value = Data::unit();
        for stmt in site
            .children()
            .filter(|n| n.kind() != K::BlockStatementSeparator)
        {
            let item = single(&stmt)?;
            value = if item.kind() == K::BindingStatement {
                let (name, v) = self.binding(&mut local, &item, None)?;
                local.insert(name, v);
                Data::unit()
            } else {
                self.expr(&mut local, &item)?
            };
        }
        Ok(value)
    }
}
