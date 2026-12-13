//! Build simultaneous value and row constraints. Only strict applications
//! have this rule. A computation argument consumed by a handler must go
//! through the handler elaborator, even when its value type is scalar.
use super::super::super::branch::condition;
use super::*;
mod handler;
pub(in super::super) use handler::{Arm, Clause, Handler};

pub(super) fn component(
    d: &Driver<'_>,
    fs: &[&Definition],
    schedule: &mut Schedule,
) -> Option<Check<Vec<Scheme>>> {
    let mut g = Graph::default();
    let mut locals = HashMap::new();
    let mut bodies = Vec::new();
    for &f in fs {
        let mut params = HashMap::new();
        let mut args = Vec::new();
        for param in &f.params {
            let id = g.port();
            match param {
                Param::Unit => g.require(id, Bound::UNIT),
                Param::Pattern { node, .. } => {
                    let mut parts = node.children();
                    let head = parts.next().filter(|h| h.kind() == K::IdentifierPattern)?;
                    let name = identifier(&head).ok()?;
                    if matches!(name.as_str(), "true" | "false") || tokens(&head).count() != 1 {
                        return None;
                    }
                    if let Some(ann) = parts.next() {
                        let ty = one(&ann, K::TypeExpression).ok()?;
                        if ann.kind() != K::PatternTypeAnnotation || parts.next().is_some() {
                            return None;
                        }
                        g.require(id, primitive(d, &ty)?);
                    }
                    if name != "_" && params.insert(name, id).is_some() {
                        return None;
                    }
                }
            }
            args.push(id);
        }
        let result = g.port();
        if let Some(ty) = &f.result {
            g.require(result, primitive(d, ty)?);
        }
        let now = g.row();
        let mut root = result;
        for (i, input) in args.into_iter().rev().enumerate() {
            let latent = if i == 0 { now } else { g.row() };
            root = g.arrow(input, root, latent);
        }
        locals.insert(std::ptr::from_ref(f), root);
        bodies.push((params, result, now, root));
    }
    let mut dots = Vec::new();
    for (f, (params, result, now, _)) in fs.iter().zip(&bodies) {
        let mut source = Source {
            d,
            params,
            locals: &locals,
            g: &mut g,
            dots: &mut dots,
            in_arm: false,
            owner: schedule.ids[&std::ptr::from_ref(*f)],
            schedule,
        };
        let out = source.expr(&f.body, *now)?;
        g.flow(out, *result);
    }
    handler::resolve(d, &locals, &mut g, dots, schedule)?;
    if !g.solve()? {
        return Some(Err(mismatch(&fs[0].body)));
    }
    if fs.len() > 1 {
        g.collapse_cycles();
    }
    bodies
        .into_iter()
        .map(|(_, _, _, root)| g.generalize(root))
        .collect::<Option<Vec<_>>>()
        .map(Ok)
}

fn primitive(d: &Driver<'_>, ty: &Node) -> Option<Bound> {
    if ty.first_child().is_some() || tokens(ty).count() != 1 {
        return None;
    }
    Some(Bound::scalar(
        d.types.aliases.primitive(&identifier(ty).ok()?)?,
    ))
}

struct Source<'a, 'lib> {
    d: &'a Driver<'lib>,
    params: &'a HashMap<String, Id>,
    locals: &'a HashMap<*const Definition, Id>,
    g: &'a mut Graph,
    dots: &'a mut Vec<handler::Dot>,
    in_arm: bool,
    owner: usize,
    schedule: &'a mut Schedule,
}

impl Source<'_, '_> {
    fn expr(&mut self, n: &Node, now: Id) -> Option<Id> {
        match n.kind() {
            K::IndentedStatementBlock | K::BracedStatementBlockExpression => self.block(n, now),
            K::CatchExpression => self.catch(n, now),
            K::OperatorChain => self.chain(n, now),
            K::ParenthesizedExpression if n.first_child().is_none() => {
                Some(self.g.literal(Bound::UNIT))
            }
            K::ParenthesizedExpression | K::MlArgument => self.expr(&single(n).ok()?, now),
            K::IntegerLiteral => Some(self.g.literal(Bound::scalar(Base::Int))),
            K::FloatLiteral => Some(self.g.literal(Bound::scalar(Base::Float))),
            K::StringLiteral if n.first_child().is_none() => {
                Some(self.g.literal(Bound::scalar(Base::Str)))
            }
            K::IdentifierExpression if tokens(n).count() == 1 => self.name(&identifier(n).ok()?),
            K::IfExpression => {
                let (test, left, right) = condition::split_if(n).ok()?;
                let bit = self.expr(&test, now)?;
                self.g.require(bit, Bound::scalar(Base::Bool));
                let out = self.g.port();
                for n in [left, right] {
                    let x = self.expr(&n, now)?;
                    self.g.flow(x, out);
                }
                Some(out)
            }
            _ => None,
        }
    }

    // Computed let: evaluate once and share the same value and latent
    // ports through every read, including reads through another alias.
    // Do not monomorphize a generalizable reference to a global scheme.
    fn block(&mut self, block: &Node, now: Id) -> Option<Id> {
        use super::super::super::{children, expressions::strip};
        let mut env = self.params.clone();
        let mut result = None;
        for stmt in block
            .children()
            .filter(|s| s.kind() != K::BlockStatementSeparator)
        {
            if stmt.kind() != K::Statement {
                return None;
            }
            let item = single(&stmt).ok()?;
            let mut local = Source {
                d: self.d,
                locals: self.locals,
                params: &env,
                g: self.g,
                dots: self.dots,
                in_arm: self.in_arm,
                owner: self.owner,
                schedule: self.schedule,
            };
            if item.kind() == K::BindingStatement {
                let [header, body] = children(&item, [K::BindingHeader, K::BindingBody]).ok()?;
                let name =
                    identifier(&one(&one(&header, K::Pattern).ok()?, K::IdentifierPattern).ok()?)
                        .ok()?;
                let rhs = single(&body).ok()?;
                if let Ok(head) = strip(&rhs).and_then(|c| one(&c, K::IdentifierExpression))
                    && let Ok(key) = identifier(&head)
                    && !env.contains_key(&key)
                    && matches!(self.d.globals.get(&key), Some(Data::Function(_)))
                {
                    return None;
                }
                let id = local.expr(&rhs, now)?;
                if name != "_" {
                    env.insert(name, id);
                }
                result = None;
            } else {
                result = Some(local.expr(&item, now)?);
            }
        }
        result
    }

    fn name(&mut self, name: &str) -> Option<Id> {
        if matches!(name, "true" | "false") {
            return Some(self.g.literal(Bound::scalar(Base::Bool)));
        }
        if let Some(p) = self.params.get(name) {
            return Some(*p);
        }
        match self.d.globals.get(name)? {
            Data::Function(f) => {
                if let Some(id) = self.locals.get(&Rc::as_ptr(f)) {
                    Some(*id)
                } else {
                    let Some(s) = f.inferred.get() else {
                        self.schedule.defer(self.owner, Rc::as_ptr(f));
                        return None;
                    };
                    Some(s.instantiate(self.g))
                }
            }
            Data::Scalar(b, _) => Some(self.g.literal(Bound::scalar(*b))),
            _ => None,
        }
    }

    fn chain(&mut self, n: &Node, now: Id) -> Option<Id> {
        let mut nodes: Vec<_> = n.children().collect();
        if nodes.last().is_some_and(|node| node.kind() == K::FieldTail) {
            if self.in_arm {
                return None;
            }
            let field = nodes.pop()?;
            let name = identifier(&field).ok()?;
            if name == "show"
                || self.d.attached.has(&name)
                || self.d.methods.keys().any(|(_, key)| key == &name)
            {
                return None;
            }
            let action = self.g.row();
            let value = self.apply(nodes, action)?;
            let result = self.g.port();
            self.dots.push(handler::Dot {
                owner: self.owner,
                site: field.text_range().start().into(),
                name,
                action,
                value,
                now,
                result,
            });
            return Some(result);
        }
        self.apply(nodes, now)
    }

    fn apply(&mut self, nodes: Vec<Node>, now: Id) -> Option<Id> {
        let mut parts = nodes.into_iter().peekable();
        let head = parts.next()?;
        if !self.in_arm && head.kind() == K::IdentifierExpression && parts.len() == 1 {
            let name = identifier(&head).ok()?;
            if !self.params.contains_key(&name)
                && let Some(Data::Handler(spec, None)) = self.d.globals.get(&name)
            {
                let h = self.d.effects.catalog.simple_handler(spec)?;
                let arg = parts.next()?;
                if !matches!(
                    arg.kind(),
                    K::CallTail | K::MlArgument | K::ColonApplicationTail
                ) {
                    return None;
                }
                let action = self.g.row();
                let value = self.expr(&single(&arg).ok()?, action)?;
                return self.handle(h, action, value, now, false);
            }
        }
        let mut f = if let Some(path) = parts.next_if(|p| p.kind() == K::PathTail) {
            if head.kind() != K::IdentifierExpression {
                return None;
            }
            let owner = identifier(&head).ok()?;
            let name = identifier(&path).ok()?;
            if self.d.types.owner(&owner).is_some()
                || self
                    .d
                    .effects
                    .catalog
                    .method(&owner, &name, &head)
                    .is_some()
            {
                return None;
            }
            let (op, input, output) = self
                .d
                .effects
                .catalog
                .strict_operation(&owner, &name, &head)?;
            let x = match parts.next() {
                Some(arg) if arg.kind() == K::CallTail && arg.first_child().is_none() => {
                    self.g.literal(Bound::UNIT)
                }
                Some(arg)
                    if matches!(
                        arg.kind(),
                        K::MlArgument | K::CallTail | K::ColonApplicationTail
                    ) =>
                {
                    self.expr(&single(&arg).ok()?, now)?
                }
                None if input == Bound::UNIT => self.g.literal(Bound::UNIT),
                _ => return None,
            };
            self.g.require(x, input);
            self.g.emit(op, now);
            self.g.literal(output)
        } else {
            self.expr(&head, now)?
        };
        for arg in parts {
            match arg.kind() {
                K::MlArgument | K::ColonApplicationTail => {
                    let x = self.expr(&single(&arg).ok()?, now)?;
                    f = self.g.call(f, x, now);
                }
                K::CallTail if arg.first_child().is_none() => {
                    let x = self.g.literal(Bound::UNIT);
                    f = self.g.call(f, x, now);
                }
                K::CallTail => {
                    for a in arg.children() {
                        let x = self.expr(&a, now)?;
                        f = self.g.call(f, x, now);
                    }
                }
                _ => return None,
            }
        }
        Some(f)
    }
}
