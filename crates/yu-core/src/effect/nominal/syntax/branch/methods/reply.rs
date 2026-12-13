//! Lower resolved reply expressions into the same shallow machine used
//! by ordinary effect methods. See Fresh.Effect.Branch.Reply.lower.
use super::super::super::{
    acts, declarations,
    expressions::{argument, number, strip},
    operators::Infix,
};
use super::super::{
    Prelude,
    condition::{self, Group},
};
use super::{
    Arm, Cause, Diagnostic, K, Methods, Node, children, error, identifier, one, tokens, unsupported,
};
use crate::effect::{Instr, Pattern, Value};
use std::collections::HashMap;

pub(super) struct Reply<'a> {
    methods: &'a Methods,
    lib: &'a Prelude,
    types: &'a declarations::Scope,
    k: Option<&'a str>,
    // Each value arm binds a hidden operand. Continuations live in an
    // independent stack and their indices do not shift under a binding.
    depth: usize,
    locals: HashMap<String, usize>,
}

impl Reply<'_> {
    pub(super) fn lower(
        methods: &Methods,
        lib: &Prelude,
        types: &declarations::Scope,
        expr: &Node,
        x: String,
        k: Option<&str>,
    ) -> Result<Instr, Diagnostic> {
        let name = (!matches!(x.as_str(), "_" | "true" | "false")).then_some(x);
        Reply {
            methods,
            lib,
            types,
            k,
            depth: 1,
            locals: name.into_iter().map(|x| (x, 0)).collect(),
        }
        .expr(expr)
    }

    fn expr(&mut self, expr: &Node) -> Result<Instr, Diagnostic> {
        let site = strip(expr)?;
        let ns: Vec<_> = site.children().collect();
        let e = condition::parse(self.lib, &ns, &site)?;
        self.group(e, &site)
    }

    fn group(&mut self, g: Group<'_>, site: &Node) -> Result<Instr, Diagnostic> {
        match g {
            Group::Operand([head]) => self.atom(head),
            Group::Operand([head, tail]) if head.kind() == K::IdentifierExpression => {
                let name = identifier(head)?;
                if self.k != Some(name.as_str()) || self.slot(&name).is_some() {
                    return Err(unsupported(head));
                }
                let arg = self.expr(&argument(tail)?)?;
                match arg {
                    Instr::Lit(Value::Int(n)) => Ok(Instr::Resume(0, n)),
                    Instr::Lit(_) => Err(error(tail, Cause::InconsistentTypes)),
                    value => Ok(Instr::Seq(
                        Box::new(value),
                        Box::new(Instr::ResumeVar(0, 0)),
                    )),
                }
            }
            Group::Operand([head, name, tail])
                if head.kind() == K::IdentifierExpression && name.kind() == K::PathTail =>
            {
                let op = self.methods.operation(self.methods.parent(head)?, name)?;
                match self.expr(&argument(tail)?)? {
                    Instr::Lit(Value::Bit(v)) => Ok(Instr::Send(op, v)),
                    Instr::Lit(_) => Err(error(tail, Cause::InconsistentTypes)),
                    test => Ok(branch(
                        test,
                        Instr::Send(op.clone(), true),
                        Instr::Send(op, false),
                    )),
                }
            }
            Group::Not(x) => Ok(branch(self.group(*x, site)?, bit(false), bit(true))),
            Group::Binary(Infix::Eq, x, y) => {
                let a = self.group(*x, site)?;
                let b = self.group(*y, site)?;
                match (a, b) {
                    (Instr::Lit(Value::Int(0)), t) | (t, Instr::Lit(Value::Int(0))) => {
                        Ok(Instr::Zero(Box::new(t)))
                    }
                    _ => Err(unsupported(site)),
                }
            }
            Group::Binary(Infix::ShortCircuit { stop, close_right }, x, y) => {
                let test = self.group(*x, site)?;
                self.depth += 1;
                let mut rhs = self.group(*y, site)?;
                self.depth -= 1;
                if close_right {
                    rhs = branch(rhs, bit(true), bit(false));
                }
                Ok(if stop {
                    branch(test, bit(true), rhs)
                } else {
                    branch(test, rhs, bit(false))
                })
            }
            _ => Err(unsupported(site)),
        }
    }

    fn slot(&self, name: &str) -> Option<usize> {
        self.locals.get(name).map(|i| self.depth - 1 - i)
    }

    fn atom(&mut self, node: &Node) -> Result<Instr, Diagnostic> {
        match node.kind() {
            K::IntegerLiteral => Ok(Instr::Lit(Value::Int(
                number(node)?
                    .try_into()
                    .map_err(|_| error(node, Cause::IntegerRange))?,
            ))),
            K::IdentifierExpression => {
                let name = identifier(node)?;
                match name.as_str() {
                    "true" => Ok(bit(true)),
                    "false" => Ok(bit(false)),
                    x => self
                        .slot(x)
                        .map(Instr::Read)
                        .ok_or_else(|| error(node, Cause::Unknown(name))),
                }
            }
            K::ParenthesizedExpression
                if tokens(node).map(|t| t.kind()).eq([K::LParen, K::RParen]) =>
            {
                self.expr(&one(node, K::OperatorChain)?)
            }
            K::IfExpression => {
                let [yes, no] = children(node, [K::IfArm, K::ElseArm])?;
                let [c, a] = children(&yes, [K::Condition, K::OperatorChain])?;
                let test = self.expr(&one(&c, K::OperatorChain)?)?;
                self.depth += 1;
                let left = self.expr(&a)?;
                let right = self.expr(&one(&no, K::OperatorChain)?)?;
                self.depth -= 1;
                Ok(branch(test, left, right))
            }
            K::BracedStatementBlockExpression | K::IndentedStatementBlock => self.block(node),
            _ => Err(unsupported(node)),
        }
    }

    fn block(&mut self, node: &Node) -> Result<Instr, Diagnostic> {
        let base = self.depth;
        let mut shadowed: Vec<(String, Option<usize>)> = Vec::new();
        let mut statements = acts::statements(node).peekable();
        let mut prefix = Vec::new();
        while let Some(stmt) = statements.next() {
            if statements.peek().is_none() {
                let last = self.expr(&one(&stmt, K::OperatorChain)?)?;
                self.depth = base;
                for (x, previous) in shadowed.into_iter().rev() {
                    if let Some(slot) = previous {
                        self.locals.insert(x, slot);
                    } else {
                        self.locals.remove(&x);
                    }
                }
                return Ok(prefix.into_iter().rev().fold(last, |rest, step| {
                    Instr::Seq(Box::new(step), Box::new(rest))
                }));
            }
            let (binder, rhs) = if let Ok(binding) = one(&stmt, K::BindingStatement) {
                let (x, mut params, rhs) = self.lib.binding_parts(&binding, self.types)?;
                if params.next().is_some() {
                    return Err(unsupported(&binding));
                }
                (Some(x), rhs)
            } else {
                (None, one(&stmt, K::OperatorChain)?)
            };
            prefix.push(self.expr(&rhs)?);
            if let Some(name) = binder {
                let old = self.locals.insert(name.clone(), self.depth);
                shadowed.push((name, old));
            }
            self.depth += 1;
        }
        Err(unsupported(node))
    }
}

fn bit(b: bool) -> Instr {
    Instr::Lit(Value::Bit(b))
}

fn branch(test: Instr, yes: Instr, no: Instr) -> Instr {
    let arm = |b, body| Arm {
        target: None,
        pattern: Pattern::Bit(b),
        body,
        guard: None,
    };
    Instr::Cases(Box::new(test), vec![arm(true, yes), arm(false, no)])
}
