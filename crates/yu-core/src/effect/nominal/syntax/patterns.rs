use super::{
    Cause, Diagnostic, K, Node, children, declarations::Scope, error, expressions::body,
    identifier, one, unsupported,
};
use crate::effect::{
    Instr,
    nominal::{Arm, Body, Key},
};
use std::ops::Range;

type Rows = (Vec<Arm>, Vec<Range<usize>>);

impl Scope {
    pub(super) fn arms(&self, owner: usize, block: &Node) -> Result<Rows, Diagnostic> {
        let mut seen = vec![false; self.count(owner)];
        let mut remaining = seen.len();
        let mut rows = Vec::new();
        let mut unreachable = Vec::new();
        for arm in block.children() {
            if arm.kind() == K::CaseArmSeparator {
                continue;
            }
            if arm.kind() != K::CaseArm {
                return Err(unsupported(&arm));
            }
            let [pat, expr] = children(&arm, [K::Pattern, K::OperatorChain])?;
            let mut parts = pat.children().peekable();
            let head = parts.next().ok_or_else(|| unsupported(&pat))?;
            if head.kind() != K::IdentifierPattern
                || matches!(identifier(&head)?.as_str(), "true" | "false")
            {
                return Err(unsupported(&pat));
            }
            let path = parts.next_if(|p| p.kind() == K::PatternPathTail);
            let tail = parts.next();
            if parts.next().is_some() {
                return Err(unsupported(&pat));
            }
            let key = self.resolve(&head, path.as_ref())?;
            let shadowed = match key {
                Some(k) if k.owner != owner => return Err(error(&pat, Cause::WrongEnum)),
                Some(k) => seen[k.tag],
                None => remaining == 0,
            };
            if shadowed {
                let r = arm.text_range();
                unreachable.push(usize::from(r.start())..usize::from(r.end()));
            }
            if let Some(key) = key {
                if self.unary(key) != tail.is_some() {
                    return Err(error(&pat, Cause::Arity));
                }
                let name = match tail {
                    None => None,
                    Some(t) => self.binding(&t)?,
                };
                rows.push(Arm {
                    key,
                    body: body(&expr, name.as_deref())?,
                });
                if !seen[key.tag] {
                    seen[key.tag] = true;
                    remaining -= 1;
                }
            } else {
                // An unresolved bare name is a binding (§3b.2). This
                // fragment permits discarding the whole enum only.
                if tail.is_some() {
                    return Err(unsupported(&pat));
                }
                let value = super::expressions::constant(&expr)?;
                let fallback = |tag| Arm {
                    key: Key { owner, tag },
                    body: Body::Ignore(Instr::Lit(value.clone())),
                };
                if remaining == 0 {
                    rows.push(fallback(0));
                } else {
                    for (tag, covered) in seen.iter_mut().enumerate() {
                        if !*covered {
                            rows.push(fallback(tag));
                            *covered = true;
                        }
                    }
                    remaining = 0;
                }
            }
        }
        Ok((rows, unreachable))
    }

    pub(super) fn binding(&self, tail: &Node) -> Result<Option<String>, Diagnostic> {
        if !matches!(
            tail.kind(),
            K::PatternMlApplicationTail | K::PatternCallTail
        ) {
            return Err(unsupported(tail));
        }
        let binder = one(&one(tail, K::Pattern)?, K::IdentifierPattern)?;
        self.argument_name(&binder)
    }

    pub(super) fn argument_name(&self, binder: &Node) -> Result<Option<String>, Diagnostic> {
        let name = identifier(binder)?;
        // §3b.2. A constructor with a payload cannot match a bare name.
        // In `result::err err` the second err binds the payload, just as
        // it does in the script emitter. Nullary variants remain tests.
        if self
            .resolve(binder, None)?
            .is_some_and(|key| !self.unary(key))
            || matches!(name.as_str(), "true" | "false")
        {
            return Err(unsupported(binder));
        }
        Ok((name != "_").then_some(name))
    }
}
