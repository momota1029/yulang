//! Intern each name once for all acts. Resolve bodies after collecting all
//! signatures, so a forward reference has the same mark as a later use.
use super::super::{
    Cause, Diagnostic, K, Node, acts, children, error, identifier, one, tokens, unsupported,
};
use crate::{
    effect::{Arm, Mark, call::Permission},
    method::Scope,
};
use std::collections::HashMap;

mod chain;
mod handler;
mod reply;
mod resolve;
mod role;

pub(super) use resolve::{Choice, Pending, Pick, Step, close};

#[derive(Default)]
pub(super) struct Methods {
    parents: HashMap<String, u64>,
    names: HashMap<String, u64>,
    ops: HashMap<(u64, u64), Mark>,
    scope: Scope,
    bodies: Vec<Handler>,
    roles: role::Catalog,
}

struct Handler {
    permit: Permission,
    ops: Vec<Arm>,
    values: Vec<Arm>,
}

impl Methods {
    pub(super) fn collect(
        lib: &super::Prelude,
        types: &super::super::declarations::Scope,
        declarations: impl Iterator<Item = Node>,
    ) -> Result<Self, Diagnostic> {
        let mut methods = Self::default();
        let mut pending = Vec::new();
        let mut instances = Vec::new();
        let mut requirements = Vec::new();
        for act in declarations {
            match act.kind() {
                K::RoleDeclaration => {
                    methods.role(types, &act, &mut requirements)?;
                    continue;
                }
                K::ImplDeclaration => {
                    instances.push(act);
                    continue;
                }
                _ => {}
            }
            let [head, block] = children(&act, [K::TypeExpression, K::IndentedStatementBlock])?;
            let owner = plain_type(&head)?;
            if methods.roles.contains(&owner) {
                return Err(error(&head, Cause::Duplicate(owner)));
            }
            if matches!(owner.as_str(), "builtin" | "_") {
                return Err(unsupported(&head));
            }
            let parent = methods.parents.len() as u64;
            if methods.parents.insert(owner.clone(), parent).is_some() {
                return Err(error(&head, Cause::Duplicate(owner)));
            }
            let mut op = 0;
            for stmt in acts::statements(&block) {
                let binding = one(&stmt, K::BindingStatement)?;
                let (pat, rhs) = acts::member_parts(&binding, &[K::PubKw, K::OurKw])?;
                let tail = if rhs.is_some() {
                    K::PatternCallTail
                } else {
                    K::PatternTypeAnnotation
                };
                let [id, arg] = children(&pat, [K::IdentifierPattern, tail])?;
                let label = identifier(&id)?;
                let next = methods.names.len() as u64;
                let name = *methods.names.entry(label.clone()).or_insert(next);
                let key = (parent, name);
                if methods.ops.contains_key(&key) || methods.scope.effect_methods.contains_key(&key)
                {
                    return Err(error(&id, Cause::Duplicate(label)));
                }
                if let Some(body) = rhs {
                    methods
                        .scope
                        .effect_methods
                        .insert(key, pending.len() as u64);
                    pending.push((parent, arg, body));
                } else {
                    signature(&arg)?;
                    methods.ops.insert(
                        key,
                        Mark {
                            parent,
                            op,
                            weight: vec![],
                        },
                    );
                    op += 1;
                }
            }
        }
        methods.roles.connect(requirements)?;
        for instance in instances {
            methods.instance(lib, types, &instance)?;
        }
        methods.roles.index_requirements();
        for (parent, arg, body) in pending {
            let handler = methods.handler(lib, types, parent, &arg, &body)?;
            methods.bodies.push(handler);
        }
        Ok(methods)
    }

    fn parent(&self, node: &Node) -> Result<u64, Diagnostic> {
        lookup(&self.parents, node)
    }

    fn name(&self, node: &Node) -> Result<u64, Diagnostic> {
        lookup(&self.names, node)
    }

    fn operation(&self, parent: u64, node: &Node) -> Result<Mark, Diagnostic> {
        self.ops
            .get(&(parent, self.name(node)?))
            .cloned()
            .ok_or_else(|| unknown(node))
    }
}

fn lookup(table: &HashMap<String, u64>, node: &Node) -> Result<u64, Diagnostic> {
    let s = identifier(node)?;
    table
        .get(&s)
        .copied()
        .ok_or_else(|| error(node, Cause::Unknown(s)))
}

fn unknown(n: &Node) -> Diagnostic {
    match identifier(n) {
        Ok(name) => error(n, Cause::Unknown(name)),
        Err(e) => e,
    }
}

fn plain_type(node: &Node) -> Result<String, Diagnostic> {
    if node.children().next().is_some() || !tokens(node).map(|t| t.kind()).eq([K::Identifier]) {
        return Err(unsupported(node));
    }
    identifier(node)
}

// The Branch operation calculus takes a bit and resumes with a natural.
fn signature(ty: &Node) -> Result<(), Diagnostic> {
    let input = one(ty, K::TypeExpression)?;
    let arrow = one(&input, K::TypeArrowTail)?;
    if !tokens(&input).map(|t| t.kind()).eq([K::Identifier])
        || identifier(&input)? != "bool"
        || !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow])
        || plain_type(&one(&arrow, K::TypeExpression)?)? != "int"
    {
        return Err(unsupported(ty));
    }
    Ok(())
}
