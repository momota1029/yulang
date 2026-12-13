//! Lists used only through Index can live in consecutive scalar locals.
//! Only the whole RHS or function result may allocate new locals here.
//! Nested expressions (including conditional arms) read existing spans.
use super::super::{expressions::argument, identifier};
use super::{Diagnostic, Expr, K, Name, Node, Scope, Value, one, unsupported};
use crate::{
    interval::list::program::{Atom, Template},
    recursive::branch::ListSpan,
};

pub(super) const EMPTY: ListSpan = ListSpan { start: 0, count: 0 };

impl<A> Scope<'_, A> {
    pub(super) fn bind_value(
        &mut self,
        rhs: &Node,
        locals: &mut Vec<Expr<A>>,
    ) -> Result<Name, Diagnostic> {
        if let Some((span, index)) = self.list_operand(rhs, locals)? {
            let Some(tail) = index else {
                return Ok(Name::List(span));
            };
            locals.push(self.read_index(span, &tail)?);
        } else {
            locals.push(self.expr(rhs)?);
        }
        Ok(Name::Slot(locals.len()))
    }

    pub(super) fn result_expr(
        &mut self,
        rhs: &Node,
        locals: &mut Vec<Expr<A>>,
    ) -> Result<Expr<A>, Diagnostic> {
        if let Some((span, index)) = self.list_operand(rhs, locals)? {
            self.read_index(span, &index.ok_or_else(|| unsupported(rhs))?)
        } else {
            self.expr(rhs)
        }
    }

    pub(super) fn read_index(
        &mut self,
        span: ListSpan,
        tail: &Node,
    ) -> Result<Expr<A>, Diagnostic> {
        if tail.kind() != K::IndexTail {
            return Err(unsupported(tail));
        }
        let key = one(&one(tail, K::IndexItem)?, K::OperatorChain)?;
        Ok(Expr::Index(span, Box::new(self.expr(&key)?)))
    }

    fn list_operand(
        &mut self,
        rhs: &Node,
        locals: &mut Vec<Expr<A>>,
    ) -> Result<Option<(ListSpan, Option<Node>)>, Diagnostic> {
        let mut parts = rhs.children();
        let first = parts.next().ok_or_else(|| unsupported(rhs))?;
        let span = match first.kind() {
            K::ListExpression => {
                let start = locals.len() + 1;
                for arg in first.children() {
                    if arg.kind() != K::OperatorChain {
                        return Err(unsupported(&arg));
                    }
                    let expr = self.expr(&arg)?;
                    locals.push(expr);
                }
                ListSpan {
                    start,
                    count: locals.len() + 1 - start,
                }
            }
            K::IdentifierExpression => {
                let id = identifier(&first)?;
                if self.locals.contains(&id)
                    || !matches!(self.names.get(&id), Some(Name::List(_) | Name::Builder(_)))
                {
                    return Ok(None);
                }
                match self.resolve(&first)? {
                    Name::List(r) => {
                        if parts.clone().nth(1).is_some() {
                            return Ok(None);
                        }
                        r
                    }
                    Name::Builder(t) => {
                        let arg = parts.next().ok_or_else(|| unsupported(rhs))?;
                        let input = self.expr(&argument(&arg)?)?;
                        instantiate(&t, input, locals, rhs)?
                    }
                    _ => unreachable!("list name just resolved"),
                }
            }
            _ => return Ok(None),
        };
        let index = parts.next();
        if parts.next().is_some() {
            return Err(unsupported(rhs));
        }
        Ok(Some((span, index)))
    }
}

/// Evaluate the argument exactly once, even if the function repeats or
/// ignores it. Bind each result slot after this shared argument.
fn instantiate<A>(
    t: &Template,
    arg: Expr<A>,
    locals: &mut Vec<Expr<A>>,
    site: &Node,
) -> Result<ListSpan, Diagnostic> {
    locals.push(arg);
    let input = locals.len();
    for v in &t.values {
        let e = match v.as_deref() {
            None => Expr::Read(input),
            Some(Atom::Num(n)) => Expr::Literal(Value::Num(n.clone())),
            Some(Atom::Bit(b)) => Expr::Literal(Value::Bit(*b)),
            Some(Atom::Text(s)) => Expr::Literal(Value::Text(s.clone())),
            Some(Atom::Float(_)) => return Err(unsupported(site)),
        };
        locals.push(e);
    }
    Ok(ListSpan {
        start: input + 1,
        count: t.values.len(),
    })
}
