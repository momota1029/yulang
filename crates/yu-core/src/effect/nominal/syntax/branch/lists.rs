//! Lists used only through Index can live in consecutive scalar locals.
//! Only the whole RHS or function result may allocate new locals here.
//! Nested expressions (including conditional arms) read existing spans.
use super::super::{expressions::argument, identifier};
use super::{
    Annotation, Diagnostic, Expr, K, Name, Node, Scope, Value, inconsistent, one, unsupported,
};
use crate::{
    interval::list::program::{Atom, Template},
    recursive::branch::{ListSpan, Union},
};

#[derive(Clone, Copy)]
pub(super) struct Operand {
    pub(super) span: ListSpan,
    pub(super) required: usize,
    // A nonempty span publishes the annotation via the bindings.
    // With zero bindings, publish it at each read instead.
    pub(super) empty_target: Option<Union>,
}

impl Operand {
    fn new(span: ListSpan) -> Self {
        Self {
            span,
            required: 0,
            empty_target: None,
        }
    }

    pub(super) fn empty(ann: Option<Annotation>, site: &Node) -> Result<Self, Diagnostic> {
        Self::new(ListSpan { start: 0, count: 0 }).publish(ann, site)
    }

    fn publish(mut self, ann: Option<Annotation>, site: &Node) -> Result<Self, Diagnostic> {
        let Some(ann) = ann else { return Ok(self) };
        let Annotation::List(ty) = ann else {
            return Err(inconsistent(site));
        };
        if self.span.count == 0 {
            if self.empty_target.is_some_and(|old| old != ty) {
                return Err(inconsistent(site));
            }
            self.empty_target = Some(ty);
        }
        Ok(self)
    }
}

fn ascribe<A>(e: Expr<A>, ty: Option<Union>) -> Expr<A> {
    match ty {
        Some(ty) => Expr::Ascribe(ty, Box::new(e)),
        None => e,
    }
}

impl<A> Scope<'_, A> {
    pub(super) fn bind_value(
        &mut self,
        rhs: &Node,
        locals: &mut Vec<Expr<A>>,
        annotation: Option<Annotation>,
        position: usize,
    ) -> Result<Name, Diagnostic> {
        let target = match annotation {
            Some(Annotation::List(ty)) => Some(ty),
            _ => None,
        };
        let expr =
            if let Some((list, index)) = self.list_operand(rhs, locals, target, position + 1)? {
                let Some(tail) = index else {
                    let mut published = list.publish(annotation, rhs)?;
                    if published.span.count > 0 {
                        published.required = position + 1;
                    }
                    return Ok(Name::List(published));
                };
                self.read_index(list, &tail)?
            } else {
                self.expr(rhs)?
            };
        locals.push(match annotation {
            Some(Annotation::Scalar(ty)) => Expr::Ascribe(ty, Box::new(expr)),
            Some(Annotation::List(_)) => return Err(inconsistent(rhs)),
            None => expr,
        });
        Ok(Name::Slot(locals.len(), position))
    }

    pub(super) fn result_expr(
        &mut self,
        rhs: &Node,
        locals: &mut Vec<Expr<A>>,
    ) -> Result<Expr<A>, Diagnostic> {
        if let Some((span, index)) = self.list_operand(rhs, locals, None, 0)? {
            self.read_index(span, &index.ok_or_else(|| unsupported(rhs))?)
        } else {
            self.expr(rhs)
        }
    }

    pub(super) fn read_index(&mut self, list: Operand, tail: &Node) -> Result<Expr<A>, Diagnostic> {
        if tail.kind() != K::IndexTail {
            return Err(unsupported(tail));
        }
        let key = one(&one(tail, K::IndexItem)?, K::OperatorChain)?;
        let read = Expr::Index(list.span, Box::new(self.expr(&key)?));
        Ok(ascribe(read, list.empty_target))
    }

    fn list_operand(
        &mut self,
        rhs: &Node,
        locals: &mut Vec<Expr<A>>,
        target: Option<Union>,
        required: usize,
    ) -> Result<Option<(Operand, Option<Node>)>, Diagnostic> {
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
                    locals.push(ascribe(expr, target));
                }
                Operand::new(ListSpan {
                    start,
                    count: locals.len() + 1 - start,
                })
            }
            K::IdentifierExpression => {
                let id = identifier(&first)?;
                if self.locals.iter().any(|names| names.contains(&id))
                    || !matches!(
                        self.names.get(self.key(&id, &first)?.as_ref()),
                        Some(Name::List(_) | Name::Builder(_))
                    )
                {
                    return Ok(None);
                }
                match self.resolve(&first)? {
                    Name::Capture(_) => return Ok(None),
                    Name::List(r) => {
                        if parts.clone().nth(1).is_some() {
                            return Ok(None);
                        }
                        r
                    }
                    Name::Builder(t) => {
                        let arg = parts.next().ok_or_else(|| unsupported(rhs))?;
                        let input = self.expr(&argument(&arg)?)?;
                        let span = instantiate(&t, input, locals, target);
                        Operand {
                            span,
                            required,
                            empty_target: None,
                        }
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
    target: Option<Union>,
) -> ListSpan {
    locals.push(arg);
    let input = locals.len();
    for v in &t.values {
        let e = match v.as_deref() {
            None => Expr::Read(input),
            Some(Atom::Num(n)) => Expr::Literal(Value::Num(n.clone())),
            Some(Atom::Bit(b)) => Expr::Literal(Value::Bit(*b)),
            Some(Atom::Text(s)) => Expr::Literal(Value::Text(s.clone())),
            Some(Atom::Rat(x)) => Expr::Literal(Value::Rat(x.clone())),
            Some(Atom::Float(x)) => Expr::Literal(Value::float(*x)),
        };
        locals.push(ascribe(e, target));
    }
    ListSpan {
        start: input + 1,
        count: t.values.len(),
    }
}
