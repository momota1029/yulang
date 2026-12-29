//! Resolve an enum consumer once. Each use shares the arm definitions
//! and allocates fresh interval centers, including on forward references.
use super::super::{
    case_table, children, declarations,
    expressions::{argument, strip},
    identifier,
};
use super::{Cause, Diagnostic, Expr, K, Node, Scope, error, one, unsupported};
use crate::{
    effect::nominal::{Error, Key},
    recursive::branch::cases::{Input, Layout, Plan},
};
use std::sync::Arc;

pub(super) type Arms = Vec<(Option<String>, Node)>;

pub(super) fn resolve(
    types: &declarations::Scope,
    param: &str,
    rhs: &Node,
    start: usize,
) -> Result<Option<(Arc<Plan>, Arms)>, Diagnostic> {
    let Ok(case) = one(rhs, K::CaseExpression) else {
        return Ok(None);
    };
    let case = super::decision::Case::read(&case)?;
    if case.ordered(types)? {
        return Ok(None);
    }
    let chain = strip(&case.subject)?;
    let Ok(id) = one(&chain, K::IdentifierExpression) else {
        return Ok(None);
    };
    if identifier(&id)? != param {
        return Ok(None);
    }
    resolve_block(types, &case.block, start)
}

fn resolve_block(
    types: &declarations::Scope,
    block: &Node,
    start: usize,
) -> Result<Option<(Arc<Plan>, Arms)>, Diagnostic> {
    let mut owner = None;
    let mut rows = Vec::new();
    let mut arms = Vec::new();
    for arm in block.children().filter(|n| n.kind() != K::CaseArmSeparator) {
        if owner.is_none() {
            let [pat, _] = children(&arm, [K::Pattern, K::OperatorChain])?;
            if let Ok(head) = one(&pat, K::IdentifierPattern)
                && matches!(identifier(&head)?.as_str(), "true" | "false")
            {
                return Ok(None);
            }
        }
        let row = case_table::pattern(types, &arm, owner)?;
        owner = Some(row.owner);
        rows.push((
            Key {
                owner: row.owner,
                tag: row.tag,
            },
            start + arms.len(),
        ));
        arms.push((row.binder, row.rhs));
    }
    let owner = owner.ok_or_else(|| unsupported(block))?;
    let plan = Plan::resolve(&types.decl(owner), rows).map_err(|e| {
        let name = match &e {
            Error::Missing(key) => types.qualified(*key),
            _ => None,
        };
        Diagnostic {
            constructor: name.map(String::into_boxed_str),
            shape: None,
            origins: None,
            source: None,
            ..error(block, Cause::Type(e))
        }
    })?;
    Ok(Some((Arc::new(plan), arms)))
}

impl<A> Scope<'_, A> {
    pub(super) fn inline_case(
        &mut self,
        test: &Node,
        block: &Node,
    ) -> Result<Option<Expr<A>>, Diagnostic> {
        let offset = self.lifted.len();
        let Some((plan, arms)) = resolve_block(self.types, block, self.base + offset)? else {
            return Ok(None);
        };
        // Reserve the indices before descending into nested cases.
        self.lifted.resize_with(offset + arms.len(), || None);
        for (i, (binder, rhs)) in arms.into_iter().enumerate() {
            let f = self.function(binder.unwrap_or_default(), &rhs)?;
            self.lifted[offset + i] = Some((f, rhs));
        }
        Ok(Some(self.dispatch(plan, test)?))
    }

    pub(super) fn dispatch(&mut self, f: Arc<Plan>, arg: &Node) -> Result<Expr<A>, Diagnostic> {
        let input = self.input(f.owner(), arg)?;
        Ok(Expr::Case(f, Box::new(input)))
    }

    fn input(&mut self, owner: usize, node: &Node) -> Result<Input<A>, Diagnostic> {
        let chain = strip(node)?;
        let mut parts = chain.children().peekable();
        let head = parts.next().ok_or_else(|| unsupported(&chain))?;
        if head.kind() == K::IfExpression && parts.peek().is_none() {
            let (cond, left, right) = super::condition::split_if(&head)?;
            return Ok(Input::Branch(
                self.expr(&cond)?,
                Box::new(self.input(owner, &left)?),
                Box::new(self.input(owner, &right)?),
            ));
        }
        if let Some((key, arg)) = self.constructor(&chain)? {
            if key.owner != owner {
                return Err(error(&head, Cause::WrongEnum));
            }
            let value = arg.map(|n| self.expr(&n)).transpose()?;
            return Ok(Input::Make(key, value));
        }
        Ok(Input::Value(self.layout(owner), self.expr(&chain)?))
    }

    pub(super) fn layout(&mut self, owner: usize) -> Arc<Layout> {
        self.layouts
            .entry(owner)
            .or_insert_with(|| Arc::new(self.types.result_layout(owner)))
            .clone()
    }

    pub(super) fn constructor(
        &self,
        chain: &Node,
    ) -> Result<Option<(Key, Option<Node>)>, Diagnostic> {
        let mut parts = chain.children().peekable();
        let Some(head) = parts.next().filter(|n| n.kind() == K::IdentifierExpression) else {
            return Ok(None);
        };
        if super::super::tokens(&head)
            .next()
            .is_some_and(|t| t.kind() == K::SigilIdentifier)
        {
            return Ok(None);
        }
        let name = identifier(&head)?;
        let path = parts.next_if(|p| p.kind() == K::PathTail);
        if path.is_some() {
            if self.types.owner(&name).is_none() {
                return Ok(None);
            }
        } else if self.locals.iter().any(|(names, _)| names.contains(&name)) || self.has_name(&name)
        {
            return Ok(None);
        }
        let Some(key) = self.types.resolve(&head, path.as_ref())? else {
            return Ok(None);
        };
        // The scalar case helper has a scalar return slot. Constructor
        // results, including nullary and multi-field tags, need the
        // caller's representation. Let the ordinary checker determine
        // their arity after resolving any lexical shadowing (§3b.2).
        if self.external.is_some() && self.labels.is_empty() {
            return Err(unsupported(chain));
        }
        let arg = parts.next();
        if self.types.unary(key) != arg.is_some() || parts.next().is_some() {
            return Err(error(chain, Cause::Arity));
        }
        Ok(Some((key, arg.as_ref().map(argument).transpose()?)))
    }
}
