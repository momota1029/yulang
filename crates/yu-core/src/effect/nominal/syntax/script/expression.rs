use super::super::{
    branch::condition::{self, Group},
    expressions::number,
    list,
    message::{self, Part},
    operators::Infix,
};
use super::*;

impl Driver<'_> {
    pub(super) fn expr(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        match n.kind() {
            K::OperatorChain => {
                let nodes = n.children().collect::<Vec<_>>();
                if nodes.last().is_some_and(|n| n.kind() == K::AssignmentTail) {
                    return self.assign(env, n, &nodes);
                }
                if let Some((op, rest)) = nodes.split_first()
                    && op.kind() == K::PrefixOperatorUse
                    && let Some(mark) = tokens(op)
                        .next()
                        .and_then(|t| self.lib.escapes.operations.get(t.text()))
                {
                    let (id, rest) = if let [id, arg, ..] = rest
                        && arg.kind() == K::MlArgument
                        && let Some(name) = labels::name(id)
                    {
                        let Data::Label(labels::Label::Return {
                            mark: bound,
                            id: to,
                        }) = self.lookup(env, &name, id)?
                        else {
                            return Err(mismatch(id));
                        };
                        if bound != *mark {
                            return Err(mismatch(id));
                        }
                        (to, &rest[1..])
                    } else {
                        (
                            *env.exits
                                .get(mark)
                                .ok_or_else(|| error(op, Cause::Unhandled(mark.clone())))?,
                            rest,
                        )
                    };
                    let g = condition::parse(self.lib, rest, n)?;
                    let value = self.group(env, g, n)?;
                    return self.return_to(id, mark, value, op);
                }
                let group = condition::parse(self.lib, &nodes, n)?;
                self.group(env, group, n)
            }
            K::LambdaExpression => Ok(Data::Lambda(
                Rc::new(env.clone()),
                identifier(n)?,
                single(n)?,
            )),
            K::ForStatement => self.for_in(env, n),
            K::MlArgument => self.expr(env, &single(n)?),
            K::IntegerLiteral => Ok(Data::literal(Value::Num(number(n)?))),
            K::FloatLiteral => Ok(Data::literal(Value::float(list::float(n)?))),
            K::StringLiteral => self.string(env, n),
            K::IdentifierExpression | K::NullfixOperatorUse => {
                if let Some(name) = labels::name(n) {
                    return self.lookup(env, &name, n);
                }
                if let Some(t) = tokens(n).next()
                    && t.kind() == K::SigilIdentifier
                {
                    let Data::Cell(v) = self.lookup(env, t.text(), n)? else {
                        return Err(mismatch(n));
                    };
                    return self.snapshot(&v, n);
                }
                let name = identifier(n)?;
                if tokens(n).count() != 1 {
                    return Err(unsupported(n));
                }
                match name.as_str() {
                    "true" | "false" => Ok(Data::literal(Value::Bit(name == "true"))),
                    _ => self.lookup(env, &name, n),
                }
            }
            K::SymbolExpression => Ok(Data::Symbol(identifier(n)?, None)),
            K::CaseExpression => self.case(env, n),
            K::IfExpression => self.conditional(env, n),
            K::ParenthesizedExpression | K::ListExpression => {
                let mut xs = n
                    .children()
                    .map(|c| self.expr(env, &c))
                    .collect::<Check<Vec<_>>>()?;
                if n.kind() == K::ListExpression {
                    Ok(Data::List(xs.into()))
                } else if xs.len() == 1 {
                    Ok(xs.pop().unwrap())
                } else {
                    Ok(Data::Tuple(xs.into()))
                }
            }
            K::BracedStatementBlockExpression | K::IndentedStatementBlock => self.block(env, n),
            _ => Err(unsupported(n)),
        }
    }

    fn group(&mut self, env: &mut Env, g: Group<'_>, site: &Node) -> Check<Data> {
        match g {
            Group::Operand([op, n])
                if op.kind() == K::PrefixOperatorUse
                    && tokens(op)
                        .next()
                        .is_some_and(|t| self.lib.is_negation(t.text()))
                    && matches!(n.kind(), K::IntegerLiteral | K::FloatLiteral) =>
            {
                Ok(Data::literal(if n.kind() == K::IntegerLiteral {
                    Value::Num(-number(n)?)
                } else {
                    Value::float(-list::float(n)?)
                }))
            }
            Group::Operand(xs) => self.apply(env, xs, site),
            Group::Binary(Infix::ShortCircuit { stop, close_right }, a, b) => {
                let left = self.condition(env, site, |d, e| d.group(e, *a, site))?;
                // A single conditional jump skips the entire right operand,
                // including its side effects and nested handler.
                let bit = left.require(Base::Bool, site)?;
                let test = self.slot(bit);
                let gate = if stop {
                    let inverted = Expr::Branch(
                        Box::new(Expr::Read(test + 1)),
                        Box::new(Expr::Literal(Value::Bit(false))),
                        Box::new(Expr::Literal(Value::Bit(true))),
                    );
                    self.store(Base::Bool, inverted)
                } else {
                    Data::Scalar(Base::Bool, Expr::Read(test + 1))
                };
                let skip = self.unless(gate, site)?;
                let right = if close_right {
                    self.condition(env, site, |d, e| d.group(e, *b, site))?
                } else {
                    self.group(env, *b, site)?
                };
                self.patch(skip);
                self.merge(skip, right, Data::literal(Value::Bit(stop)), site)
            }
            Group::Binary(op, a, b) => {
                let l = self.group(env, *a, site)?;
                let r = self.group(env, *b, site)?;
                self.binary(l, op, r, site)
            }
            Group::Not(arg) => {
                let bit = self.condition(env, site, |d, e| d.group(e, *arg, site))?;
                let expr = Expr::Branch(
                    Box::new(bit.require(Base::Bool, site)?),
                    Box::new(Expr::Literal(Value::Bit(false))),
                    Box::new(Expr::Literal(Value::Bit(true))),
                );
                Ok(self.store(Base::Bool, expr))
            }
        }
    }

    pub(super) fn binary(&mut self, l: Data, op: Infix, r: Data, site: &Node) -> Check<Data> {
        if op == Infix::Inclusive {
            return Ok(Data::Range(flow::Range {
                start: l.int(site)?,
                end: Some(r.int(site)?),
            }));
        }
        let (a, x) = l.scalar(site)?;
        let (b, y) = r.scalar(site)?;
        let domain = match (a, b) {
            (Some(a), Some(b)) if a.below(b) => Some(b),
            (Some(a), Some(b)) if b.below(a) => Some(a),
            (Some(_), Some(_)) => return Err(mismatch(site)),
            _ if a.or(b) == Some(Base::Str) => Some(Base::Str),
            _ => None,
        };
        let (op, kind) = match (op, domain) {
            (Infix::Add, Some(Base::Str)) => (Op::Append, Some(Base::Str)),
            (_, Some(Base::Bool | Base::Str)) => return Err(mismatch(site)),
            (Infix::Eq, _) => (Op::Eq, Some(Base::Bool)),
            (Infix::Greater, _) => (Op::Greater, Some(Base::Bool)),
            (Infix::Less, _) => (Op::Less, Some(Base::Bool)),
            (Infix::Add, _) => (Op::Add, domain),
            (Infix::Sub, _) => (Op::Sub, domain),
            (Infix::Mul, _) => (Op::Mul, domain),
            (Infix::Div, _) => (
                Op::Div,
                domain.map(|t| if t == Base::Int { Base::Rat } else { t }),
            ),
            _ => return Err(unsupported(site)),
        };
        let expr = Expr::Binary(op, Box::new(x), Box::new(y));
        Ok(match kind {
            Some(t) => self.store(t, expr),
            None => self.inferred(expr),
        })
    }

    fn string(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        let parts = message::with_escapes(n, Ok, |s| {
            Some(match s {
                "\\n" => "\n",
                "\\r" => "\r",
                "\\t" => "\t",
                "\\\"" => "\"",
                "\\\\" => "\\",
                _ => return None,
            })
        })
        .map_err(|err| unsupported(&err))?;
        let mut rendered = Vec::new();
        for part in parts {
            rendered.push(match part {
                Part::Text(t) => Expr::Literal(Value::Text(t)),
                Part::Value(x) => self.expr(env, &x)?.render(&x, false)?,
            })
        }
        let e = product::join(rendered.into_iter());
        if matches!(e, Expr::Literal(_)) {
            return Ok(Data::Scalar(Base::Str, e));
        }
        Ok(self.store(Base::Str, e))
    }

    fn apply(&mut self, env: &mut Env, nodes: &[Node], site: &Node) -> Check<Data> {
        let Some((first, mut rest)) = nodes.split_first() else {
            return Err(unsupported(site));
        };
        if first.kind() == K::NullfixOperatorUse
            && let Some(op) = tokens(first).next()
            && env.get(op.text()).is_none()
            && self.globals.get(op.text()).is_none()
        {
            let label = if rest.is_empty() {
                env.loop_label
                    .ok_or_else(|| error(first, Cause::UnhandledLabel(op.text().into())))?
            } else {
                let Data::Label(labels::Label::Loop(label)) =
                    self.argument(env, &mut rest, site)?
                else {
                    return Err(mismatch(site));
                };
                if !rest.is_empty() {
                    return Err(unsupported(site));
                }
                label
            };
            return self.transfer(label, op.text(), first);
        }
        let mut v = if first.kind() == K::IdentifierExpression
            && !rest.is_empty()
            && tokens(first)
                .next()
                .is_some_and(|t| t.kind() == K::Identifier)
        {
            let name = identifier(first)?;
            if rest[0].kind() == K::PathTail {
                let path = identifier(&rest[0])?;
                rest = &rest[1..];
                if self.junction.as_ref().is_some_and(|a| a.name == name) {
                    if path == name {
                        self.condition(env, site, |d, e| d.argument(e, &mut rest, site))?
                    } else {
                        let arg = self.argument(env, &mut rest, site)?;
                        self.operation(env, &path, arg, site)?
                    }
                } else if !rest.is_empty()
                    && let Some(mark) = self.lib.escapes.handlers.get(&path)
                    && self
                        .lib
                        .exports
                        .acts
                        .get(&name)
                        .is_some_and(|a| a.handlers.contains_key(&path))
                {
                    let (binder, body, used) = labels::receiver(rest)?;
                    rest = &rest[used..];
                    self.sub(env, mark.clone(), binder, &body)?
                } else {
                    let arg = self.argument(env, &mut rest, site)?;
                    let e = arg.require(Base::Str, site)?;
                    match (name.as_str(), path.as_str()) {
                        ("out", "write") => {
                            self.push(e, Event::Write);
                            Data::unit()
                        }
                        ("builtin", "abort") => {
                            Data::Never(Some(self.push(Expr::Abort(Box::new(e)), Event::Private)))
                        }
                        _ => return Err(unsupported(site)),
                    }
                }
            } else if let Some(mark) = self.lib.escapes.handlers.get(&name)
                && env.get(&name).is_none()
                && self.globals.get(&name).is_none()
                && matches!(
                    rest[0].kind(),
                    K::MlArgument | K::CallTail | K::ColonApplicationTail
                )
            {
                let (binder, body, used) = labels::receiver(rest)?;
                rest = &rest[used..];
                self.sub(env, mark.clone(), binder, &body)?
            } else if self.shapes.contains_key(&name) {
                let arg = self.argument(env, &mut rest, site)?;
                self.construct(name, arg, site)?
            } else {
                self.expr(env, first)?
            }
        } else {
            self.expr(env, first)?
        };
        while let Some(t) = rest.first() {
            v = match t.kind() {
                K::MlArgument | K::CallTail | K::ColonApplicationTail => {
                    let arg = self.argument(env, &mut rest, site)?;
                    match v {
                        Data::Lambda(closure, name, body) => {
                            let mut local = (*closure).clone();
                            local.insert(name, arg);
                            self.call_body(&mut local, &body)?
                        }
                        Data::Function(f) => self.call(env, &f, None, vec![arg], t)?,
                        Data::Callback(f, context) => {
                            self.call(&context, &f, None, vec![arg], t)?
                        }
                        Data::Symbol(s, None) => Data::Symbol(s, Some(Rc::new(arg))),
                        _ => return Err(mismatch(t)),
                    }
                }
                K::SuffixOperatorUse => {
                    rest = &rest[1..];
                    let mut start = v.int(t)?;
                    match tokens(t).next().as_ref().map(|t| t.text()) {
                        Some("..") => (),
                        Some("<..") => start = flow::increment(start),
                        _ => return Err(unsupported(t)),
                    }
                    Data::Range(flow::Range { start, end: None })
                }
                K::FieldTail => {
                    rest = &rest[1..];
                    let key = identifier(t)?;
                    if let Data::Label(label) = v {
                        match label {
                            labels::Label::Return { mark, id } => {
                                if self.lib.escapes.operations.get(&key) != Some(&mark) {
                                    return Err(error(t, Cause::Unknown(key)));
                                }
                                let value = self.argument(env, &mut rest, t)?;
                                self.return_to(id, &mark, value, t)?
                            }
                            labels::Label::Loop(targets) => self.transfer(targets, &key, t)?,
                        }
                    } else if let Data::Record(_, fields) = &v
                        && let Some(x) = fields.get(&key)
                    {
                        x.clone()
                    } else if let Some(ty) = v.nominal()
                        && let Some(f) = self.methods.get(&(ty.into(), key.clone())).cloned()
                    {
                        let args = (0..f.params.len())
                            .map(|_| self.argument(env, &mut rest, site))
                            .collect::<Check<_>>()?;
                        self.call(env, &f, Some(v), args, t)?
                    } else if let Data::Record(Some(owner), fields) = &v
                        && self.attached.has(&key)
                    {
                        // Elaborate the key exactly once, including any effects,
                        // even when the specialized body only reads a field.
                        let input = self.argument(env, &mut rest, t)?;
                        let field = self.attached.select(owner, &key, input, t)?;
                        fields[field].clone()
                    } else if key == "show" {
                        self.store(Base::Str, v.render(t, false)?)
                    } else {
                        let f = self
                            .methods
                            .get(&(String::new(), key.clone()))
                            .cloned()
                            .ok_or_else(|| error(t, Cause::Unknown(key)))?;
                        self.call(env, &f, Some(v), Vec::new(), t)?
                    }
                }
                _ => return Err(unsupported(t)),
            };
        }
        Ok(v)
    }

    fn argument(&mut self, env: &mut Env, rest: &mut &[Node], site: &Node) -> Check<Data> {
        let Some((node, tail)) = rest.split_first() else {
            return Err(error(site, Cause::Arity));
        };
        *rest = tail;
        if node.kind() == K::CallTail && node.children().next().is_none() {
            return Ok(Data::unit());
        }
        if !matches!(
            node.kind(),
            K::MlArgument | K::CallTail | K::ColonApplicationTail
        ) {
            return Err(unsupported(node));
        }
        let arg = single(node)?;
        if arg.kind() == K::BracedStatementBlockExpression {
            return self.record(env, &arg);
        }
        if let Ok(block) = one(&arg, K::BracedStatementBlockExpression)
            && block.children().all(|n| {
                n.kind() == K::BlockStatementSeparator
                    || n.first_child()
                        .and_then(|c| c.last_child())
                        .is_some_and(|c| c.kind() == K::ColonApplicationTail)
            })
        {
            return self.record(env, &block);
        }
        match self.expr(env, &arg)? {
            Data::Function(f) => Ok(Data::Callback(f, Rc::new(env.handlers()))),
            x => Ok(x),
        }
    }
}
