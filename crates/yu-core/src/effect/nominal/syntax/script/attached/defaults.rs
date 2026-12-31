//! §6.1. Infer the contract once, in the scope of the role. A concrete
//! impl may replace its body, but cannot specialize that contract.
use super::*;

#[derive(Clone)]
pub(in super::super) struct Member {
    pattern: Node,
    name: String,
    receiver: String,
    argument: Option<Node>,
    expr: Node,
}

impl Driver<'_> {
    pub(in super::super) fn infer_role_defaults(&mut self) -> Check<()> {
        let mut pending = self
            .attached
            .roles
            .values()
            .flat_map(|r| r.defaults.iter().map(|m| (r.signature.clone(), m.clone())))
            .collect::<Vec<_>>();
        pending.sort_by_key(|(sig, _)| sig.id);
        // A default may use a method declared later. Retry unresolved
        // bodies only while a new signature has become available.
        while !pending.is_empty() {
            let count = pending.len();
            let mut deferred = Vec::new();
            let mut failure = None;
            for (sig, m) in pending {
                let role = &self.attached.roles[&sig.name];
                if role.methods.contains_key(&m.name) {
                    return Err(
                        self.locate(&m.pattern, error(&m.pattern, Cause::Duplicate(m.name)))
                    );
                }
                // A default declares a parameter even if every impl overrides
                // its body. Resolve it in the declaring source, not at an impl.
                let argument = m
                    .argument
                    .as_ref()
                    .map(|site| {
                        let name = self
                            .types_at(site)
                            .argument_name(site)?
                            .unwrap_or_else(|| "_".into());
                        if name == m.receiver {
                            return Err(error(site, Cause::Duplicate(name)));
                        }
                        Ok(name)
                    })
                    .transpose()
                    .map_err(|e| self.locate(&m.pattern, e))?;
                match self.default_contract(&sig, &m.receiver, argument.as_deref(), &m.expr) {
                    Ok(mut contract) => {
                        contract.access = member_access(&m.pattern, &self.attached.bands);
                        let role = self.attached.roles.get_mut(&sig.name).unwrap();
                        role.methods.insert(m.name.clone(), contract);
                        self.attached
                            .methods
                            .entry(m.name)
                            .or_default()
                            .push(sig.name.clone());
                    }
                    Err(e) => {
                        failure.get_or_insert_with(|| self.locate(&m.expr, e));
                        deferred.push((sig, m));
                    }
                }
            }
            if count == deferred.len() {
                return Err(failure.unwrap());
            }
            pending = deferred;
        }
        Ok(())
    }
}

pub(super) fn extract(owner: &str, members: &mut Vec<(Node, Option<Node>)>) -> Check<Vec<Member>> {
    members
        .extract_if(.., |(_, rhs)| rhs.is_some())
        .map(|(pattern, expr)| {
            let mut parts = pattern.children();
            let this = parts
                .next()
                .filter(|n| n.kind() == K::IdentifierPattern)
                .ok_or_else(|| unsupported(&pattern))?;
            let receiver = identifier(&this)?;
            if owner.strip_prefix('\'') != Some(&receiver) {
                return Err(unsupported(&this));
            }
            let field = parts
                .next()
                .filter(|n| n.kind() == K::PatternFieldTail)
                .ok_or_else(|| unsupported(&pattern))?;
            let name = identifier(&field)?;
            let argument = match parts.next() {
                Some(tail)
                    if tail.kind() == K::PatternMlApplicationTail && parts.next().is_none() =>
                {
                    let arg = one(&tail, K::Pattern)?;
                    let arg = super::super::super::branch::decision::pattern::ungroup(&arg);
                    Some(one(&arg, K::IdentifierPattern)?)
                }
                Some(_) => return Err(unsupported(&pattern)),
                None => None,
            };
            Ok(Member {
                pattern,
                name,
                receiver,
                argument,
                expr: expr.unwrap(),
            })
        })
        .collect()
}

pub(super) fn supply(defaults: &[Member], members: &mut Vec<(Node, Option<Node>)>) -> Check<()> {
    let provided = members
        .iter()
        .map(|(pat, _)| {
            let field = pat
                .children()
                .find(|n| n.kind() == K::PatternFieldTail)
                .ok_or_else(|| unsupported(pat))?;
            identifier(&field)
        })
        .collect::<Check<HashSet<_>>>()?;
    for m in defaults {
        if !provided.contains(&m.name) {
            members.push((m.pattern.clone(), Some(m.expr.clone())));
        }
    }
    Ok(())
}
