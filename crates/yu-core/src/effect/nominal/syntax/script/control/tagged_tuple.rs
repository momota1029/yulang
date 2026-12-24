//! A directly constructed structural tag exposes a fixed positional payload.
//! Project the rows, not their tests or bindings, into the ordinary case matrix.
use super::super::super::branch::decision::pattern::{self, Atom};
use super::*;

pub(in super::super) struct Case {
    pub(in super::super) argument: Node,
    pub(in super::super) arms: Vec<(Node, Option<Node>, Node)>,
}

// Recognize only a syntactically known tag with one argument, not an
// arbitrary expression returning a variant. The probe never changes state.
fn tagged_argument(subject: &Node) -> Option<(String, Node)> {
    let mut expr = subject.clone();
    loop {
        match expr.kind() {
            K::ParenthesizedExpression if !product::comma(&expr) => {}
            K::OperatorChain => {
                let mut parts = expr.children();
                let head = parts.next()?;
                if head.kind() == K::SymbolExpression
                    && let Some(tail) = parts.next()
                {
                    if parts.next().is_some() || !matches!(tail.kind(), K::MlArgument | K::CallTail)
                    {
                        return None;
                    }
                    return Some((identifier(&head).ok()?, single(&tail).ok()?));
                }
            }
            _ => return None,
        }
        expr = single(&expr).ok()?;
    }
}

impl Case {
    // Every row must use the known tag or an anonymous whole-subject
    // wildcard. No other tag's binders enter the payload matrix.
    pub(in super::super) fn read(d: &Driver<'_>, subject: &Node, block: &Node) -> Option<Self> {
        let (label, argument) = tagged_argument(subject)?;
        let mut tuple = argument.clone();
        loop {
            match tuple.kind() {
                K::ParenthesizedExpression if product::comma(&tuple) => break,
                K::ParenthesizedExpression | K::OperatorChain => tuple = single(&tuple).ok()?,
                _ => return None,
            }
        }
        let arity = tuple.children().count();
        if arity == 0 {
            return None;
        }
        let atom = |head: &Node| {
            let a = Atom::read(d.types_at(head), head).ok()?;
            let b = Atom::read(&d.lib.exports, head).ok()?;
            (std::mem::discriminant(&a) == std::mem::discriminant(&b)).then_some(a)
        };
        let mut destructures_tuple = false;
        let mut arms = Vec::new();
        for row in block.children().filter(|n| n.kind() == K::CaseArm) {
            let (pat, guard, body) = case_arm(&row).ok()?;
            let pat = pattern::ungroup(&pat);
            let projected = if one(&pat, K::IdentifierPattern)
                .is_ok_and(|h| identifier(&h).as_deref() == Ok("_"))
            {
                pat
            } else {
                let mut nodes = pat.children();
                let head = nodes.next()?;
                if head.kind() != K::SymbolPattern || identifier(&head).ok()? != label {
                    return None;
                }
                let tail = nodes.next()?;
                if nodes.next().is_some()
                    || !matches!(
                        tail.kind(),
                        K::PatternCallTail | K::PatternMlApplicationTail
                    )
                {
                    return None;
                }
                let child = one(&tail, K::Pattern).ok()?;
                let child_pattern = pattern::ungroup(&child);
                let head = single(&child_pattern).ok()?;
                if head.kind() == K::ParenthesizedPattern && product::comma(&head) {
                    if head.children().count() != arity {
                        return None;
                    }
                    for part in head.children() {
                        atom(&single(&pattern::ungroup(&part)).ok()?)?;
                    }
                    destructures_tuple = true;
                } else if !matches!(atom(&head)?, Atom::Bind(_)) {
                    return None;
                }
                child
            };
            arms.push((projected, guard, body));
        }
        // An all-binder tuple is still a destructuring pattern. A whole
        // payload binder alone already has a separate path.
        destructures_tuple.then_some(Self { argument, arms })
    }
}
