use super::super::{binders, children};
use super::*;

pub(super) struct Definition {
    pub entry: Option<usize>,
    pub params: Vec<Param>,
    pub body: Node,
    pub receiver: Option<String>,
    pub result: Option<Node>,
}

pub(super) enum Param {
    Unit,
    Pattern { node: Node, optional_record: bool },
}

impl Param {
    fn read(mut node: Node) -> Self {
        while let Ok(group) = one(&node, K::ParenthesizedPattern) {
            if group.first_child().is_none() {
                return Self::Unit;
            }
            let Ok(inner) = one(&group, K::Pattern) else {
                break;
            };
            node = inner;
        }
        let optional_record = node
            .first_child()
            .filter(|n| n.kind() == K::RecordPattern)
            .is_some_and(|pat| {
                pat.children().all(|field| {
                    field.kind() == K::RecordPatternField
                        && field
                            .last_child()
                            .is_some_and(|rhs| rhs.kind() == K::OperatorChain)
                })
            });
        Self::Pattern {
            node,
            optional_record,
        }
    }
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
                let mut local = Env::default();
                self.statement(&mut local, node)?;
                self.globals.publish(local);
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

    fn statement(&mut self, env: &mut Env, node: &Node) -> Check<()> {
        let [head, body] = children(node, [K::BindingHeader, K::BindingBody])?;
        let pat = one(&head, K::Pattern)?;
        if pat
            .first_child()
            .is_some_and(|x| matches!(x.kind(), K::ParenthesizedPattern | K::RecordPattern))
        {
            binders::distinct(&pat)?;
            // Evaluate the complete RHS in the old scope. Only defaults
            // may observe the bindings to their left within this pattern.
            let value = self.expr(env, &single(&body)?)?;
            return self.bind(env, &pat, value, &body);
        }
        let (name, v) = self.binding(env, node, None)?;
        if name != "_" {
            env.insert(name, v);
        }
        Ok(())
    }

    fn binding(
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
                K::PatternCallTail if part.children().next().is_none() => params.push(Param::Unit),
                K::PatternCallTail | K::PatternMlApplicationTail => {
                    for pat in part.children() {
                        binders::distinct(&pat)?;
                        params.push(Param::read(pat));
                    }
                }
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
                self.statement(&mut local, &item)?;
                Data::unit()
            } else {
                self.expr(&mut local, &item)?
            };
        }
        Ok(value)
    }
}
