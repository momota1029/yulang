//! Unary ground heads and a named result (§6.1–3). Select by role and
//! input alone. A named output can never disambiguate implementations.
//! The checked body is inlined at a dot (Fresh.Effect.Branch.Method.Mixed).
use super::super::super::declarations;
use super::super::Prelude;
use super::reply::Reply;
use super::{
    Cause, Diagnostic, K, Methods, Node, Pick, acts, children, error, identifier, one, plain_type,
    tokens, unknown, unsupported,
};
use crate::effect::{
    Instr,
    infer::{self, Domain, Point, Summary},
};
use std::collections::{HashMap, HashSet};

#[derive(Default)]
pub(super) struct Catalog {
    declarations: HashMap<String, Role>,
    visible: HashMap<(u64, Head), Vec<usize>>,
    bodies: Vec<HashMap<u64, Instr>>,
    needs: crate::method::demand::Requirements,
    blocked: HashSet<(u64, Head)>,
    labels: Vec<String>,
}

struct Role {
    id: u64,
    output: String,
    default: Option<Head>,
    methods: HashSet<u64>,
}

impl Catalog {
    pub(super) fn contains(&self, name: &str) -> bool {
        self.declarations.contains_key(name)
    }

    /// An inherited requirement is directed and preserves the input.
    /// Resolve after all headers, including forward references.
    pub(super) fn connect(&mut self, edges: Vec<(u64, Node)>) -> Result<(), Diagnostic> {
        for (r, target) in edges {
            let name = plain_type(&target)?;
            let s = self
                .declarations
                .get(&name)
                .ok_or_else(|| unknown(&target))?;
            self.needs.require(r, s.id);
        }
        Ok(())
    }

    /// Freeze after collecting every visible instance in this scope.
    pub(super) fn index_requirements(&mut self) {
        let heads = self.visible.keys().map(|&(_, head)| head);
        self.blocked = self.needs.blocked(heads, |r, a| {
            matches!(self.visible.get(&(r, a)).map(Vec::as_slice), Some([_]))
        });
    }

    pub(super) fn choose(
        &self,
        s: &Summary,
        r: u64,
        name: u64,
        site: &Node,
    ) -> Result<Pick, Diagnostic> {
        let mut points = s.values.iter();
        let Some(first) = points.next().and_then(Head::of) else {
            return Err(unsupported(site));
        };
        if !points.all(|p| Head::of(p) == Some(first)) {
            return Err(error(site, Cause::InconsistentTypes));
        }
        let k = match self.visible.get(&(r, first)).map(Vec::as_slice) {
            None | Some([]) => return Err(unknown(site)),
            Some([k]) => *k,
            _ => return Err(error(site, Cause::Ambiguous(identifier(site)?))),
        };
        if self.blocked.contains(&(r, first)) {
            // Recover the first witness in declaration order only on failure.
            let needs = self.needs.reachable(r);
            let mut missing = None;
            for &needed in &needs[1..] {
                match self.visible.get(&(needed, first)).map(Vec::as_slice) {
                    Some([_]) => {}
                    None | Some([]) => {
                        missing.get_or_insert(needed);
                    }
                    _ => {
                        return Err(error(
                            site,
                            Cause::Ambiguous(self.labels[needed as usize].clone()),
                        ));
                    }
                }
            }
            if let Some(id) = missing {
                return Err(error(
                    site,
                    Cause::Unknown(self.labels[id as usize].clone()),
                ));
            }
        }
        Ok(Pick::Role(k, name))
    }

    pub(super) fn body(&self, k: usize, name: u64) -> &Instr {
        &self.bodies[k][&name]
    }
}

impl Methods {
    pub(super) fn role(
        &mut self,
        types: &declarations::Scope,
        node: &Node,
        edges: &mut Vec<(u64, Node)>,
    ) -> Result<(), Diagnostic> {
        let [head, block] = children(node, [K::TypeExpression, K::IndentedStatementBlock])?;
        let role = identifier(&head)?;
        if self.roles.contains(&role)
            || self.parents.contains_key(&role)
            || types.declared_type(&role)
        {
            return Err(error(&head, Cause::Duplicate(role)));
        }
        let arg = one(&one(&head, K::TypeApplyArgument)?, K::TypeExpression)?;
        let params = declarations::parameters(&arg)?;
        let mut keys = params.keys();
        let receiver = keys
            .next()
            .and_then(|x| x.strip_prefix('\''))
            .ok_or_else(|| unsupported(&arg))?;
        if keys.next().is_some() {
            return Err(unsupported(&arg));
        }
        let id = self.scope.roles.len() as u64;
        let mut statements = acts::statements(&block).peekable();
        while let Some(clause) = statements.next_if(|n| n.kind() == K::WhereClause) {
            let [x, needed] = children(&clause, [K::TypeExpression, K::TypeExpression])?;
            if !tokens(&clause).map(|t| t.kind()).eq([K::WhereKw, K::Colon])
                || declarations::parameters(&x)? != params
            {
                return Err(unsupported(&clause));
            }
            edges.push((id, needed));
        }
        let (output, methods) = members(statements)?;
        let output = output.ok_or_else(|| unsupported(&head))?;
        let default = if output.children().next().is_some() {
            Some(Head::read(types, &one(&output, K::TypeExpression)?)?)
        } else {
            None
        };
        let output = identifier(&output)?;
        let mut names = HashSet::new();
        for (pattern, body) in methods {
            let [x, field, anno] = children(
                &pattern,
                [
                    K::IdentifierPattern,
                    K::PatternFieldTail,
                    K::PatternTypeAnnotation,
                ],
            )?;
            if body.is_some()
                || identifier(&x)? != receiver
                || plain_type(&one(&anno, K::TypeExpression)?)? != output
            {
                return Err(unsupported(&pattern));
            }
            let label = identifier(&field)?;
            let next = self.names.len() as u64;
            let name = *self.names.entry(label.clone()).or_insert(next);
            if !names.insert(name) {
                return Err(error(&field, Cause::Duplicate(label)));
            }
            self.scope.role_methods.insert((id, name), name);
        }
        self.roles.labels.push(role.clone());
        self.scope.roles.push(id);
        self.roles.declarations.insert(
            role,
            Role {
                id,
                output,
                default,
                methods: names,
            },
        );
        Ok(())
    }

    pub(super) fn instance(
        &mut self,
        lib: &Prelude,
        types: &declarations::Scope,
        node: &Node,
    ) -> Result<(), Diagnostic> {
        let [head, block] = children(node, [K::TypeExpression, K::IndentedStatementBlock])?;
        let role = self
            .roles
            .declarations
            .get(&identifier(&head)?)
            .ok_or_else(|| unknown(&head))?;
        let (input, named) = inputs(&head)?;
        let input = Head::read(types, &input)?;
        let (output, methods) = members(acts::statements(&block))?;
        if let (Some(_), Some(ty)) = (&named, &output) {
            return Err(error(ty, Cause::Duplicate(role.output.clone())));
        }
        let output = if let Some(ty) = named.or(output) {
            if identifier(&ty)? != role.output {
                return Err(unknown(&ty));
            }
            Head::read(types, &one(&ty, K::TypeExpression)?)?
        } else {
            role.default
                .ok_or_else(|| error(&head, Cause::Unknown(role.output.clone())))?
        };

        let mut bodies = HashMap::new();
        let values = input.domain();
        for (pat, rhs) in methods {
            let [x, field] = children(&pat, [K::IdentifierPattern, K::PatternFieldTail])?;
            let name = self.name(&field)?;
            if !role.methods.contains(&name) {
                return Err(unknown(&field));
            }
            let x = identifier(&x)?;
            if matches!(x.as_str(), "true" | "false") {
                return Err(unsupported(&pat));
            }
            let rhs = rhs.ok_or_else(|| unsupported(&pat))?;
            let body = Reply::lower(self, lib, types, &rhs, x, None)?;
            let out = infer::local(&body, &values, &|_, _| false)
                .map_err(|_| error(&rhs, Cause::InconsistentTypes))?;
            if !out.row.is_empty() || !out.values.iter().all(|p| Head::of(p) == Some(output)) {
                return Err(error(&rhs, Cause::InconsistentTypes));
            }
            if bodies.insert(name, body).is_some() {
                return Err(error(&field, Cause::Duplicate(identifier(&field)?)));
            }
        }
        if bodies.len() != role.methods.len() {
            return Err(error(&head, Cause::InconsistentTypes));
        }
        self.roles
            .visible
            .entry((role.id, input))
            .or_default()
            .push(self.roles.bodies.len());
        self.roles.bodies.push(bodies);
        Ok(())
    }
}

type Members = (Option<Node>, Vec<(Node, Option<Node>)>);

fn members(statements: impl Iterator<Item = Node>) -> Result<Members, Diagnostic> {
    let mut output = None;
    let mut methods = vec![];
    for stmt in statements {
        if let Ok(ty) = one(&stmt, K::TypeDeclaration) {
            if let Some(prev) = output.replace(ty) {
                return Err(error(&prev, Cause::Duplicate(identifier(&prev)?)));
            }
        } else {
            methods.push(acts::member_parts(
                &one(&stmt, K::BindingStatement)?,
                &[K::OurKw, K::PubKw],
            )?);
        }
    }
    Ok((output, methods))
}

fn inputs(head: &Node) -> Result<(Node, Option<Node>), Diagnostic> {
    if let Ok(arg) = one(head, K::TypeApplyArgument) {
        return Ok((one(&arg, K::TypeExpression)?, None));
    }
    let args = one(head, K::TypeCallTail)?;
    if let Ok([x, _]) = children(&args, [K::TypeExpression, K::TypeCallClose]) {
        return Ok((x, None));
    }
    let [x, y, _] = children(
        &args,
        [K::TypeExpression, K::TypeNamedArgument, K::TypeCallClose],
    )?;
    Ok((x, Some(y)))
}

// The current Branch VM supports these two untagged domains.
#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum Head {
    Int,
    Bool,
}

impl Head {
    fn of(p: &Point) -> Option<Self> {
        match p {
            Point::Int(_) => Some(Self::Int),
            Point::Bit(_) => Some(Self::Bool),
            Point::Tag(..) => None,
        }
    }

    fn read(types: &declarations::Scope, node: &Node) -> Result<Self, Diagnostic> {
        let name = plain_type(node)?;
        if types.declared_type(&name) {
            return Err(unsupported(node));
        }
        match name.as_str() {
            "int" => Ok(Self::Int),
            "bool" => Ok(Self::Bool),
            _ => Err(unsupported(node)),
        }
    }

    fn domain(self) -> Domain {
        match self {
            Self::Int => [Point::Int(())].into(),
            Self::Bool => infer::booleans(),
        }
    }
}
