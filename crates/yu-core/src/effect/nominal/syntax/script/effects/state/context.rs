//! §5.3, ScriptContextCode. A single lexical continuation is the
//! hole. Arithmetic on its result is delayed until the action returns.
//! Only immutable scalar leaves may move across that resumption.
use super::*;
use crate::effect::nominal::syntax::{expressions::number, operators::Infix};
use condition::Group;

pub(super) struct Call<'a> {
    pub k: &'a Resumption,
    pub argument: Node,
    pub context: Option<Expr>,
}

impl Action<&dyn apply::Pipe> {
    pub(super) fn reinstallation<'a>(
        &self,
        d: &Driver<'_>,
        env: &'a Env,
        spec: &Rc<Template>,
    ) -> Option<Call<'a>> {
        if let Some((name, argument)) = self.call() {
            let k = continuation(env, &name, &argument)?;
            return (Rc::ptr_eq(&k.spec, spec)
                && k.source.is_none_or(|i| {
                    Event::kind(&d.publish, i) == Kind::Queued(k.owner, k.operation)
                }))
            .then_some(Call {
                k,
                argument,
                context: None,
            });
        }
        // The window VM uses one raw result cell and no replacement
        // state. Ordinary calls outside the handler need no second parse.
        if !spec.parameters.unary()
            || !d
                .effects
                .emitting_arms
                .iter()
                .any(|(h, _)| Rc::ptr_eq(h, spec))
        {
            return None;
        }
        let mut reader = Reader {
            lib: d.lib,
            env,
            hole: None,
        };
        let expr = match self {
            Self::Argument(n) => reader.chain(&condition::body(n.clone()).ok()?)?,
            Self::Pipe(g, _) => reader.expression(&g.view())?,
        };
        let (k, argument) = reader.hole?;
        if !Rc::ptr_eq(&k.spec, spec) || k.source.is_some() || !matches!(expr, Expr::Binary(..)) {
            return None;
        }
        Some(Call {
            k,
            argument,
            context: Some(expr),
        })
    }
}

fn continuation<'a>(env: &'a Env, name: &Node, arg: &Node) -> Option<&'a Resumption> {
    if !matches!(
        arg.kind(),
        K::CallTail | K::MlArgument | K::ColonApplicationTail
    ) {
        return None;
    }
    let Data::Resume(k) = env.get(&identifier(name).ok()?)? else {
        return None;
    };
    Some(k)
}

struct Reader<'a, 'b> {
    lib: &'b Prelude,
    env: &'a Env,
    hole: Option<(&'a Resumption, Node)>,
}

impl Reader<'_, '_> {
    fn chain(&mut self, n: &Node) -> Option<Expr> {
        let chain = strip(n).ok()?;
        let parts = chain.children().collect::<Vec<_>>();
        self.expression(&condition::parse(self.lib, &parts, &chain).ok()?)
    }

    fn expression(&mut self, g: &Group<'_>) -> Option<Expr> {
        match g {
            Group::Binary(op, l, r) => {
                let op = match op {
                    Infix::Add => Op::Add,
                    Infix::Sub => Op::Sub,
                    Infix::Mul => Op::Mul,
                    _ => return None,
                };
                Some(Expr::Binary(
                    op,
                    Box::new(self.expression(l)?),
                    Box::new(self.expression(r)?),
                ))
            }
            Group::Operand([n]) => match n.kind() {
                K::ParenthesizedExpression => self.chain(&single(n).ok()?),
                K::BracedStatementBlockExpression if !record_literal(n) => {
                    self.chain(&condition::body(n.clone()).ok()?)
                }
                K::IntegerLiteral => Some(Expr::Literal(Value::Num(number(n).ok()?))),
                K::IdentifierExpression => match self.env.get(&identifier(n).ok()?)? {
                    Data::Scalar(Base::Int, e) | Data::Inferred(e @ Expr::Read(_), _) => {
                        Some(e.clone())
                    }
                    _ => None,
                },
                _ => None,
            },
            Group::Operand([head, arg]) if self.hole.is_none() => {
                let (name, arg) = Action::resume_call(head.clone(), arg.clone())?;
                let k = continuation(self.env, &name, &arg)?;
                let Port::Scalar(i, _) = k.raw else {
                    return None;
                };
                self.hole = Some((k, arg));
                Some(Expr::Read(i + 1))
            }
            _ => None,
        }
    }
}
