//! Candidate edges for the scheduling pass. The actual invocation
//! graph is assembled later, from resolved calls. Retain the token at
//! declaration time so scheduling never traverses another function body.
use super::*;
use std::collections::HashSet;
use yu_syntax::SyntaxToken;

impl Driver<'_> {
    // Both the row solver and the shared-code scheduler must use the
    // declaration's scope. A path head alone is not a reference to a
    // similarly named global. Missing targets are still just hints.
    pub(in super::super) fn dependency(
        &self,
        f: &Definition,
        token: &SyntaxToken,
    ) -> Option<&Data> {
        let name = token.text();
        if f.position.is_none() {
            return self.globals.get(name);
        }
        let site = token.parent()?;
        if let Some(first) = site.next_sibling().filter(|n| n.kind() == K::PathTail) {
            let at = self.module_path(f.position, name, &first)?;
            let path = std::iter::successors(Some(first), Node::next_sibling)
                .take_while(|n| n.kind() == K::PathTail)
                .collect::<Vec<_>>();
            self.globals.get(&at.path(&site, &path).ok()?)
        } else {
            self.global_at(f.position, name, &site).ok()?
        }
    }
}

pub(super) fn read(
    body: &Node,
    name: &str,
    parameters: &HashSet<String>,
) -> (bool, Vec<SyntaxToken>) {
    let mut self_reference = false;
    let mut references = Vec::new();
    let mut scope = Scope::default();
    for n in body.descendants() {
        match n.kind() {
            K::BindingStatement => scope.binding(&n),
            K::LambdaExpression => scope.lambda(&n),
            K::CaseArm | K::CatchArm => scope.arm(&n),
            K::IdentifierExpression | K::PrefixOperatorUse => {
                let Some(t) = tokens(&n).next() else { continue };
                self_reference |= t.text() == name;
                if !parameters.contains(t.text()) && !scope.local(&t) {
                    references.push(t);
                }
            }
            _ => (),
        }
    }
    (self_reference, references)
}

#[derive(Default)]
struct Scope {
    until: HashMap<String, u32>,
    pending: Vec<(u32, u32, HashSet<String>)>,
}

impl Scope {
    fn hide(&mut self, name: String, end: u32) {
        let old = self.until.entry(name).or_default();
        *old = (*old).max(end);
    }

    // A value does not bind its own RHS. Ranges of declarations in
    // preorder are nested or disjoint, so each pending declaration
    // enters scope exactly once on reaching the next sibling.
    fn binding(&mut self, n: &Node) {
        self.advance(n.text_range().start().into());
        let Some(block) = n.parent().and_then(|s| s.parent()).filter(|b| {
            matches!(
                b.kind(),
                K::BracedStatementBlockExpression | K::IndentedStatementBlock
            )
        }) else {
            return;
        };
        let Some(pat) = n.first_child().and_then(|h| h.first_child()) else {
            return;
        };
        if let Ok(names) = binders::names(&pat) {
            self.pending.push((
                n.text_range().end().into(),
                block.text_range().end().into(),
                names,
            ));
        }
        for part in pat
            .children()
            .filter(|p| matches!(p.kind(), K::PatternCallTail | K::PatternMlApplicationTail))
        {
            for arg in part.children() {
                self.pattern(&arg, n);
            }
        }
    }

    // The guard and body share these bindings. A pattern may itself
    // refer to the outer scope, so delay hiding until after all patterns.
    fn arm(&mut self, arm: &Node) {
        self.advance(arm.text_range().start().into());
        let mut bound = HashSet::new();
        let mut start = None;
        for pat in arm.children().take_while(|n| n.kind() == K::Pattern) {
            start = Some(pat.text_range().end().into());
            // Leave malformed patterns to the pattern checker.
            if binders::arm_names(&pat, &mut bound).is_err() {
                return;
            }
        }
        if let Some(pc) = start
            && !bound.is_empty()
        {
            self.pending
                .push((pc, arm.text_range().end().into(), bound));
        }
    }

    fn pattern(&mut self, pat: &Node, body: &Node) {
        if let Ok(names) = binders::names(pat) {
            for key in names {
                self.hide(key, body.text_range().end().into());
            }
        }
    }

    fn lambda(&mut self, n: &Node) {
        if let Some(pat) = n.first_child().filter(|p| p.kind() == K::Pattern) {
            self.pattern(&pat, n);
        } else if let Ok(key) = identifier(n) {
            self.hide(key, n.text_range().end().into());
        }
    }

    fn advance(&mut self, pc: u32) {
        while self
            .pending
            .last()
            .is_some_and(|(start, _, _)| *start <= pc)
        {
            let (_, end, names) = self.pending.pop().unwrap();
            for key in names {
                self.hide(key, end);
            }
        }
    }

    fn local(&mut self, t: &SyntaxToken) -> bool {
        let pc = u32::from(t.text_range().start());
        self.advance(pc);
        self.until.get(t.text()).is_some_and(|&end| pc < end)
    }
}
