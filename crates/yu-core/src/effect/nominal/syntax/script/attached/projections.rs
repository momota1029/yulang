//! §6.3, ReceiverOutputs. A method result may refer to a type-only
//! prerequisite on its receiver. Index those declarations before
//! checking the dependent bodies. The method key never selects a field.
use super::*;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in super::super) struct Projection {
    pub parent: String,
    pub field: String,
}

#[derive(Default)]
struct Family {
    fields: std::collections::BTreeSet<String>,
    entries: HashMap<String, Option<HashMap<String, Output>>>,
}

struct Pending {
    owner: String,
    head: Node,
    block: Node,
    clauses: Vec<Node>,
    input: (Node, Option<Node>),
}

#[derive(Default)]
pub(super) struct TypeRoles {
    references: Vec<(Projection, Node)>,
    families: HashMap<String, Family>,
    declarations: Vec<(String, String, Node, Node)>,
    pending: Vec<Pending>,
    pub(super) pairs: Vec<(Node, Node, ReceiverKey)>,
}

pub(super) fn arguments(receiver: Option<&Node>, goal: &Node) -> Check<(Node, Node)> {
    let args = one(goal, K::TypeCallTail)?;
    let (input, named) = if let Some(input) = receiver {
        let [named, _] = children(&args, [K::TypeNamedArgument, K::TypeCallClose])?;
        (input.clone(), named)
    } else {
        let [input, named, _] = children(
            &args,
            [K::TypeExpression, K::TypeNamedArgument, K::TypeCallClose],
        )?;
        (input, named)
    };
    Ok((input, named))
}

impl TypeRoles {
    pub(super) fn project(
        &mut self,
        clause: Node,
        owner: &str,
        key: Option<&str>,
    ) -> Check<(Projection, String)> {
        let goals = conditions::goals(&clause)?;
        let [(receiver, goal)] = goals.as_slice() else {
            return Err(unsupported(&clause));
        };
        let (input, named) = arguments(receiver.as_ref(), goal)?;
        let var = bare_variable(&one(&named, K::TypeExpression)?)?;
        if bare_variable(&input)? != owner || var == owner || Some(var.as_str()) == key {
            return Err(mismatch(&clause));
        }
        let p = Projection {
            parent: identifier(goal)?,
            field: identifier(&named)?,
        };
        self.references.push((p.clone(), clause));
        Ok((p, var))
    }

    pub(super) fn has_block_output(&self) -> bool {
        self.families
            .get("Format")
            .is_some_and(|f| f.fields.contains("block"))
    }

    pub(super) fn contains(&self, name: &str) -> bool {
        self.families.contains_key(name)
    }

    pub(super) fn is_empty(&self) -> bool {
        self.families.is_empty()
    }

    pub(super) fn declare(&mut self, name: String, outputs: Vec<Node>) -> Check<()> {
        let mut fields = std::collections::BTreeSet::new();
        for output in outputs {
            if output.first_child().is_some() {
                return Err(unsupported(&output));
            }
            fields.insert(identifier(&output)?);
        }
        self.families.insert(
            name,
            Family {
                fields,
                ..Default::default()
            },
        );
        Ok(())
    }

    pub(super) fn collect(&mut self, role: String, owner: String, head: Node, block: Node) {
        self.declarations.push((role, owner, head, block));
    }

    pub(super) fn defer(
        &mut self,
        owner: &str,
        head: &Node,
        block: &Node,
        clauses: Vec<Node>,
        input: (Node, Option<Node>),
    ) {
        self.pending.push(Pending {
            owner: owner.into(),
            head: head.clone(),
            block: block.clone(),
            clauses,
            input,
        });
    }

    pub(super) fn lookup(&self, p: &Projection, owner: &str, site: &Node) -> Check<Output> {
        let family = &self.families[&p.parent];
        let entry = family
            .entries
            .get(owner)
            .ok_or_else(|| error(site, Cause::Unknown(p.parent.clone())))?;
        let values = entry
            .as_ref()
            .ok_or_else(|| error(site, Cause::Ambiguous(p.parent.clone())))?;
        Ok(values[&p.field])
    }
}

impl Catalog {
    pub(in super::super) fn finish_projections(
        &mut self,
        shapes: &Shapes,
        effects: &effects::Catalog,
        argument_name: &impl Fn(&Node) -> Check<Option<String>>,
    ) -> Check<()> {
        for (p, node) in std::mem::take(&mut self.type_roles.references) {
            let family = self
                .type_roles
                .families
                .get(&p.parent)
                .ok_or_else(|| error(&node, Cause::Unknown(p.parent.clone())))?;
            if !family.fields.contains(&p.field) {
                return Err(error(&node, Cause::Unknown(p.field.clone())));
            }
        }
        for (role, owner, head, block) in std::mem::take(&mut self.type_roles.declarations) {
            let shape = shapes
                .get(&owner)
                .ok_or_else(|| error(&head, Cause::Unknown(owner.clone())))?;
            if !shape.vars.is_empty() {
                return Err(error(&head, Cause::Arity));
            }
            let (decls, methods) = roles::declarations(acts::statements(&block))?;
            if !methods.is_empty() {
                return Err(error(&block, Cause::InvalidConstruction));
            }
            let mut values = HashMap::new();
            for decl in decls {
                let field = identifier(&decl)?;
                if !self.type_roles.families[&role].fields.contains(&field) {
                    return Err(error(&decl, Cause::Unknown(field)));
                }
                let ty = one(&decl, K::TypeExpression)?;
                let output = if let Some(id) = self.nominal_key(&ty)? {
                    Output::Nominal(id)
                } else {
                    Output::Direct(Column::Fixed(primitive(&self.aliases, &ty)?))
                };
                values.insert(field, output);
            }
            let family = self.type_roles.families.get_mut(&role).unwrap();
            if let Some(missing) = family
                .fields
                .iter()
                .find(|name| !values.contains_key(*name))
            {
                return Err(error(&head, Cause::Unknown(missing.clone())));
            }
            family
                .entries
                .entry(owner)
                .and_modify(|slot| *slot = None)
                .or_insert(Some(values));
        }
        for (head, block, input) in std::mem::take(&mut self.type_roles.pairs) {
            let role = &self.roles[&identifier(&head)?];
            let projection = role
                .signature
                .projection
                .as_ref()
                .ok_or_else(|| unsupported(&head))?;
            let output = self.type_roles.lookup(projection, input.name(), &head)?;
            self.install_unary_ready(
                (&head, Some(&block), Vec::new()),
                effects,
                input,
                &HashMap::new(),
                None,
                Some(output),
                argument_name,
            )?;
        }
        for p in std::mem::take(&mut self.type_roles.pending) {
            let shape = &shapes[&p.owner];
            self.install_ready(
                &p.owner,
                Keyed::Record(shape),
                &shape.vars,
                (&p.head, &p.block, p.clauses),
                effects,
                p.input,
                argument_name,
            )?;
        }
        Ok(())
    }
}
