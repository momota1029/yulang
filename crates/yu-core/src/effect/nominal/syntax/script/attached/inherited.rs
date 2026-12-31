//! §6.3, InheritedRoles.exact. Follow role edges on the very same
//! receiver. Do not inspect impls, associated outputs or callback types.
use super::*;

#[derive(Default)]
pub(super) struct Parents {
    direct: Vec<(String, Node)>,
    // Cache names, not signatures. Impl collection replaces signatures.
    reachable: std::cell::OnceCell<Vec<String>>,
}

impl Parents {
    pub(super) fn read(
        owner: &str,
        statements: &mut std::iter::Peekable<impl Iterator<Item = Node>>,
    ) -> Check<Self> {
        let mut result = Self::default();
        while let Some(clause) = statements.next_if(|n| n.kind() == K::WhereClause) {
            for (receiver, goal) in conditions::goals(&clause)? {
                let var = match receiver {
                    Some(r) if goal.first_child().is_none() => bare_variable(&r)?,
                    None => parameter(&one(&goal, K::TypeApplyArgument)?)?,
                    _ => return Err(unsupported(&goal)),
                };
                if var != owner {
                    return Err(unsupported(&goal));
                }
                result.direct.push((identifier(&goal)?, goal));
            }
        }
        Ok(result)
    }
}

impl Catalog {
    // Check even unused clauses, after collecting forward declarations.
    pub(in super::super) fn validate_parents(&self) -> Check<()> {
        let errors = self
            .roles
            .values()
            .flat_map(|role| &role.parents.direct)
            .filter_map(|(name, node)| {
                let cause = match self.roles.get(name) {
                    Some(r) if r.signature.unary.is_some() => return None,
                    Some(_) => Cause::Arity,
                    None if self.operator_role(name, node).is_some() => {
                        return Some(unsupported(node));
                    }
                    None => Cause::Unknown(name.clone()),
                };
                Some(error(node, cause))
            });
        if let Some(e) = errors.min_by_key(|e| e.range.start) {
            return Err(e);
        }
        Ok(())
    }

    pub(in super::super) fn inherited(&self, name: &str) -> impl Iterator<Item = &Arc<Signature>> {
        let names = self
            .roles
            .get(name)
            .filter(|r| !r.parents.direct.is_empty())
            .map(|root| {
                root.parents.reachable.get_or_init(|| {
                    let mut seen = HashSet::from([name]);
                    let mut work = vec![root];
                    let mut order = Vec::new();
                    while let Some(role) = work.pop() {
                        for (key, _) in &role.parents.direct {
                            if seen.insert(key.as_str()) {
                                order.push(key.clone());
                                work.push(&self.roles[key]);
                            }
                        }
                    }
                    order
                })
            });
        names
            .into_iter()
            .flatten()
            .map(|n| &self.roles[n].signature)
    }
}
