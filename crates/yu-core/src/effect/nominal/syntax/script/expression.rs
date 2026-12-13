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
                let group = condition::parse(self.lib, &nodes, n)?;
                self.group(env, group, n)
            }
            K::IntegerLiteral => Ok(Data::literal(Value::Num(number(n)?))),
            K::FloatLiteral => Ok(Data::literal(Value::float(list::float(n)?))),
            K::StringLiteral => self.string(env, n),
            K::IdentifierExpression => {
                if let Some(t) = tokens(n).next()
                    && t.kind() == K::SigilIdentifier
                {
                    let Data::Cell(v) = self.lookup(env, t.text(), n)? else {
                        return Err(mismatch(n));
                    };
                    return Ok(v.borrow().clone());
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
            Group::Operand(xs) => self.apply(env, xs, site),
            Group::Binary(op, a, b) => {
                let l = self.group(env, *a, site)?;
                let r = self.group(env, *b, site)?;
                self.binary(l, op, r, site)
            }
            Group::Not(_) => Err(unsupported(site)),
        }
    }

    pub(super) fn binary(&mut self, l: Data, op: Infix, r: Data, site: &Node) -> Check<Data> {
        let (a, x) = l.scalar(site)?;
        let (b, y) = r.scalar(site)?;
        let domain = if a.below(b) {
            b
        } else if b.below(a) {
            a
        } else {
            return Err(mismatch(site));
        };
        let (op, kind) = match (op, domain) {
            (Infix::Add, Base::Str) => (Op::Append, Base::Str),
            (Infix::Eq, Base::Int) => (Op::Eq, Base::Bool),
            (_, Base::Bool | Base::Str) => return Err(mismatch(site)),
            (Infix::Add, _) => (Op::Add, domain),
            (Infix::Sub, _) => (Op::Sub, domain),
            (Infix::Mul, _) => (Op::Mul, domain),
            (Infix::Div, _) => (
                Op::Div,
                if domain == Base::Int {
                    Base::Rat
                } else {
                    domain
                },
            ),
            _ => return Err(unsupported(site)),
        };
        Ok(self.store(kind, Expr::Binary(op, Box::new(x), Box::new(y))))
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
                let arg = self.argument(env, &mut rest, site)?;
                let (b, e) = arg.scalar(site)?;
                if b != Base::Str {
                    return Err(mismatch(site));
                }
                match (name.as_str(), path.as_str()) {
                    ("out", "write") => {
                        self.push(e, Event::Write);
                        Data::unit()
                    }
                    ("builtin", "abort") => self.store(Base::Str, Expr::Abort(Box::new(e))),
                    _ => return Err(unsupported(site)),
                }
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
                        Data::Function(f) => self.call(&f, None, vec![arg], t)?,
                        Data::Symbol(s, None) => Data::Symbol(s, Some(Rc::new(arg))),
                        _ => return Err(mismatch(t)),
                    }
                }
                K::FieldTail => {
                    rest = &rest[1..];
                    let key = identifier(t)?;
                    if let Data::Record(_, fields) = &v
                        && let Some(x) = fields.get(&key)
                    {
                        x.clone()
                    } else if let Some(ty) = v.nominal()
                        && let Some(f) = self.methods.get(&(ty.into(), key.clone())).cloned()
                    {
                        let args = (0..f.params.len())
                            .map(|_| self.argument(env, &mut rest, site))
                            .collect::<Check<_>>()?;
                        self.call(&f, Some(v), args, t)?
                    } else if key == "show" {
                        self.store(Base::Str, v.render(t, false)?)
                    } else {
                        let f = self
                            .methods
                            .get(&(String::new(), key.clone()))
                            .cloned()
                            .ok_or_else(|| error(t, Cause::Unknown(key)))?;
                        self.call(&f, Some(v), Vec::new(), t)?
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
        self.expr(env, &arg)
    }
}
