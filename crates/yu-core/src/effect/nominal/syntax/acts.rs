//! Resolve annotated operations and tail-resuming catch expressions.
//! Names are local to the declaring act. Operation indices are stable
//! under renaming, and lookup never depends on hash table iteration.
use super::{Cause, Diagnostic, K, Node, children, error, identifier, one, tokens, unsupported};
use crate::effect::{
    Mark,
    fold::{Arm, Source, Table},
};
use std::collections::HashMap;

mod handlers;
pub(super) use handlers::lower as check_handler;
mod wrappers;
pub(super) use wrappers::{Reader, construction};

#[derive(Default)]
pub(super) struct Act {
    pub operations: HashMap<String, Operation>,
    pub handlers: HashMap<String, Handler>,
    pub factories: HashMap<String, Factory>,
}

pub(super) struct Handler {
    pub has_state: bool,
    pub arms: Table,
}

pub(super) struct Factory {
    pub owner: String,
    pub field: String,
    pub load: Mark,
    pub save: Mark,
}

#[derive(Clone)]
pub(super) struct Operation {
    pub mark: Mark,
    pub input: Ty,
    pub output: Ty,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Ty {
    Unit,
    Param,
    Never,
    Result,
}

impl Act {
    pub(super) fn parse(node: &Node, parent: u64) -> Result<(String, Self), Diagnostic> {
        let [head, block] = children(node, [K::TypeExpression, K::IndentedStatementBlock])?;
        let name = identifier(&head)?;
        let param = variable(&one(&one(&head, K::TypeApplyArgument)?, K::TypeExpression)?)?;
        let mut act = Act::default();
        let mut functions = Vec::new();
        for stmt in statements(&block) {
            let binding = one(&stmt, K::BindingStatement)?;
            let (pat, body) = binding_parts(&binding)?;
            if let Some(expr) = body {
                functions.push((pat, expr));
                continue;
            }
            let [id, ty] = children(&pat, [K::IdentifierPattern, K::PatternTypeAnnotation])?;
            let label = identifier(&id)?;
            let sig = one(&ty, K::TypeExpression)?;
            let mut pieces = sig.children().peekable();
            let arg = pieces.next_if(|n| n.kind() != K::TypeArrowTail);
            let tail = pieces
                .next()
                .filter(|c| c.kind() == K::TypeArrowTail)
                .ok_or_else(|| unsupported(&sig))?;
            if !tokens(&tail).map(|t| t.kind()).eq([K::Arrow]) {
                return Err(unsupported(&tail));
            }
            if pieces.next().is_some() {
                return Err(unsupported(&sig));
            }
            let input = simple_type(&sig, arg.into_iter(), &param)?;
            let result = one(&tail, K::TypeExpression)?;
            let output = simple_type(&result, result.children(), &param)?;
            if input == Ty::Never {
                return Err(unsupported(&sig));
            }
            let mark = Mark {
                parent,
                op: act.operations.len() as u64,
                weight: vec![],
            };
            if act
                .operations
                .insert(
                    label.clone(),
                    Operation {
                        mark,
                        input,
                        output,
                    },
                )
                .is_some()
            {
                return Err(error(&id, Cause::Duplicate(label)));
            }
        }
        for (pat, expr) in functions {
            let mut parts = pat.children();
            let id = parts
                .next()
                .filter(|n| n.kind() == K::IdentifierPattern)
                .ok_or_else(|| unsupported(&pat))?;
            let label = identifier(&id)?;
            if act.operations.contains_key(&label)
                || act.handlers.contains_key(&label)
                || act.factories.contains_key(&label)
            {
                return Err(error(&id, Cause::Duplicate(label)));
            }
            let args = parts
                .next()
                .filter(|n| n.kind() == K::PatternCallTail)
                .ok_or_else(|| unsupported(&pat))?;
            if let Some(ty) = parts.next() {
                if ty.kind() != K::PatternTypeAnnotation || parts.next().is_some() {
                    return Err(unsupported(&pat));
                }
                let (table, _, _) = handlers::lower(
                    |n| act.operation(n).cloned(),
                    &label,
                    &param,
                    &args,
                    &ty,
                    &expr,
                )?;
                act.handlers.insert(label, table);
            } else {
                empty_call(&args)?;
                let f = wrappers::factory(&act, &expr)?;
                act.factories.insert(label, f);
            }
        }
        Ok((name, act))
    }

    fn operation(&self, node: &Node) -> Result<&Operation, Diagnostic> {
        let name = identifier(node)?;
        self.operations
            .get(&name)
            .ok_or_else(|| error(node, Cause::Unknown(name)))
    }
}

pub(super) fn statements(block: &Node) -> impl Iterator<Item = Node> {
    block
        .children()
        .filter(|n| n.kind() != K::BlockStatementSeparator)
}

fn binding_parts(node: &Node) -> Result<(Node, Option<Node>), Diagnostic> {
    member_parts(node, &[K::PubKw])
}

pub(super) fn member_parts(
    node: &Node,
    visibility: &[K],
) -> Result<(Node, Option<Node>), Diagnostic> {
    let (pat, body) = member_binding(node, visibility)?;
    Ok((pat, body.map(|n| one(&n, K::OperatorChain)).transpose()?))
}

// The caller chooses the allowed body forms for this declaration.
pub(super) fn member_binding(
    node: &Node,
    visibility: &[K],
) -> Result<(Node, Option<Node>), Diagnostic> {
    let mut parts = node.children();
    let header = parts
        .next()
        .filter(|n| n.kind() == K::BindingHeader)
        .ok_or_else(|| unsupported(node))?;
    if !tokens(&header).any(|t| visibility.contains(&t.kind())) {
        return Err(unsupported(&header));
    }
    let body = parts.next();
    if let Some(n) = &body
        && n.kind() != K::BindingBody
    {
        return Err(unsupported(n));
    }
    if parts.next().is_some() {
        return Err(unsupported(node));
    }
    Ok((one(&header, K::Pattern)?, body))
}

pub(super) fn variable(node: &Node) -> Result<String, Diagnostic> {
    let mut ts = tokens(node);
    let t = ts
        .next()
        .filter(|t| t.kind() == K::SigilIdentifier)
        .ok_or_else(|| unsupported(node))?;
    if ts.next().is_some() {
        return Err(unsupported(node));
    }
    Ok(t.text().to_owned())
}

fn simple_type(
    node: &Node,
    mut parts: impl Iterator<Item = Node>,
    param: &str,
) -> Result<Ty, Diagnostic> {
    if let Some(unit) = parts.next() {
        if unit.kind() != K::ParenthesizedTypeGroup
            || tokens(node).next().is_some()
            || parts.next().is_some()
        {
            return Err(unsupported(node));
        }
        empty_call(&unit)?;
        return Ok(Ty::Unit);
    }
    let mut ts = tokens(node);
    let ty = ts.next().ok_or_else(|| unsupported(node))?;
    if ts.next().is_some() {
        return Err(unsupported(node));
    }
    match ty.text() {
        "never" => Ok(Ty::Never),
        t if t == param => Ok(Ty::Param),
        _ => Err(unsupported(node)),
    }
}

pub(super) fn empty_call(node: &Node) -> Result<(), Diagnostic> {
    if node.children().next().is_none() && tokens(node).map(|t| t.kind()).eq([K::LParen, K::RParen])
    {
        Ok(())
    } else {
        Err(unsupported(node))
    }
}

fn local(expr: &Node) -> Result<String, Diagnostic> {
    identifier(&one(expr, K::IdentifierExpression)?)
}

fn pattern(pat: &Node) -> Result<String, Diagnostic> {
    identifier(&one(pat, K::IdentifierPattern)?)
}
