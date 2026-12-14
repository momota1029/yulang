//! §5.8a. A dot can delimit its receiver, but only the completed receiver
//! row can justify that delimiter. Reserve the entry address first, then
//! install exactly one handler there or leave the direct path untouched.
use super::*;
use crate::method::{Scope, Selection, Target};

struct Pending {
    parent: u64,
    owner: String,
    pat: Node,
    body: Node,
    position: Option<usize>,
}

#[derive(Default)]
pub(super) struct Methods {
    pending: Vec<Pending>,
    names: HashMap<String, u64>,
    scope: Scope,
    // Include parents caught by arms of a different act. They also need
    // the correct visibility mask if that handler is subsequently chosen.
    watched: Vec<Rc<Vec<u64>>>,
    bodies: Vec<Rc<Template>>,
}

pub(in super::super) struct Receiver {
    pub(in super::super) tail: usize,
    name: u64,
    region: emit::Action,
}

impl Methods {
    pub(super) fn defer(
        &mut self,
        parent: u64,
        owner: &str,
        pat: Node,
        body: Node,
        position: Option<usize>,
    ) {
        self.pending.push(Pending {
            parent,
            owner: owner.into(),
            pat,
            body,
            position,
        });
    }

    fn lookup(&self, parent: u64, key: &str) -> Option<Rc<Template>> {
        let id = self
            .scope
            .effect_methods
            .get(&(parent, *self.names.get(key)?))?;
        Some(self.bodies[*id as usize].clone())
    }
}

impl Catalog {
    pub(in super::super) fn has_method(&self, name: &str) -> bool {
        self.methods.names.contains_key(name)
    }

    pub(in super::super) fn inferred_method(
        &self,
        name: &str,
        parents: impl Iterator<Item = u64>,
    ) -> Option<(usize, rows::Handler)> {
        let id = *self.methods.names.get(name)?;
        match self.methods.scope.resolve(id, Some(&[]), parents) {
            Selection::Unique(Target::Effect(_, i)) => Some((
                i as usize,
                self.row_handler(&self.methods.bodies[i as usize])?,
            )),
            _ => None,
        }
    }

    pub(in super::super) fn link_methods(&mut self, types: &declarations::Scope) -> Check<()> {
        for Pending {
            parent,
            owner,
            pat,
            body,
            position,
        } in std::mem::take(&mut self.methods.pending)
        {
            let mut parts = pat.children().peekable();
            let id = parts
                .next_if(|n| n.kind() == K::IdentifierPattern)
                .ok_or_else(|| unsupported(&pat))?;
            let args = parts
                .next_if(|n| n.kind() == K::PatternCallTail)
                .ok_or_else(|| unsupported(&pat))?;
            let result = parts
                .next_if(|n| n.kind() == K::PatternTypeAnnotation)
                .map(|n| one(&n, K::TypeExpression))
                .transpose()?;
            if parts.next().is_some() {
                return Err(unsupported(&pat));
            }
            let key = identifier(&id)?;
            if self.has_operation(parent, &key) || self.methods.lookup(parent, &key).is_some() {
                return Err(error(&id, Cause::Duplicate(key)));
            }
            let arg = bindings::Param::read(one(&args, K::Pattern)?);
            let mut spec = self
                .handler(
                    &[arg],
                    &body,
                    result.as_ref(),
                    types,
                    Some(&owner),
                    &Default::default(),
                )?
                .ok_or_else(|| unsupported(&body))?;
            spec.position = position;
            let m = &mut self.methods;
            let name = *m.names.entry(key).or_insert_with(|| {
                m.watched.push(Rc::default());
                (m.watched.len() - 1) as u64
            });
            let watched = Rc::make_mut(&mut m.watched[name as usize]);
            watched.push(parent);
            watched.extend(
                spec.operations
                    .iter()
                    .map(|(id, _, _)| self.ops[*id].mark.parent),
            );
            m.scope
                .effect_methods
                .insert((parent, name), m.bodies.len() as u64);
            m.bodies.push(Rc::new(spec));
        }
        for parents in &mut self.methods.watched {
            let parents = Rc::make_mut(parents);
            parents.sort_unstable();
            parents.dedup();
        }
        Ok(())
    }

    pub(in super::super) fn method(&self, owner: &str, key: &str, site: &Node) -> Option<Data> {
        self.methods
            .lookup(self.family(owner, site)?.0, key)
            .map(|spec| Data::Handler(spec, None))
    }
}

impl Driver<'_> {
    // In a.b.c the outer region belongs to .c. The .b arms run outside
    // their own region but inside .c, so forwarded requests remain visible.
    pub(in super::super) fn receivers(
        &mut self,
        env: &mut Env,
        nodes: &[Node],
    ) -> Check<Vec<Receiver>> {
        let mut stack = Vec::new();
        if self.effects.catalog.methods.names.is_empty() {
            return Ok(stack);
        }
        for (i, node) in nodes.iter().enumerate().rev() {
            if node.kind() != K::FieldTail {
                continue;
            }
            let methods = &self.effects.catalog.methods;
            let Some(name) = tokens(node)
                .find(|t| t.kind() == K::Identifier)
                .and_then(|t| methods.names.get(t.text()).copied())
            else {
                continue;
            };
            let region = self.begin_action(env, methods.watched[name as usize].clone());
            stack.push(Receiver {
                tail: nodes.len() - i,
                name,
                region,
            });
        }
        Ok(stack)
    }

    pub(in super::super) fn end_receiver(
        &mut self,
        env: &mut Env,
        receiver: Receiver,
        direct: bool,
        value: Data,
        site: &Node,
    ) -> Check<Data> {
        let Receiver { region, name, .. } = receiver;
        let owner = region.owner;
        env.visible.pop(owner);
        if direct {
            // The reserved jump already goes to its immediate successor.
            self.effects.active.pop();
            self.effects.parents.remove(&owner);
            return Ok(value);
        }
        let catalog = &self.effects.catalog;
        let visible = self.effects.sends[region.start..]
            .iter()
            .filter(|q| !q.hidden.contains(&owner))
            .map(|q| catalog.ops[q.operation].mark.parent);
        // A default that can request the operation need not run in
        // this particular instance. Keep the SCC's chosen method.
        let spec = if let Some(&id) = self.method_plans.get(site) {
            catalog.methods.bodies[id].clone()
        } else {
            match catalog.methods.scope.resolve(name, Some(&[]), visible) {
                Selection::Unique(Target::Effect(_, id)) => {
                    catalog.methods.bodies[id as usize].clone()
                }
                Selection::Ambiguous => {
                    return Err(error(site, Cause::Ambiguous(identifier(site)?)));
                }
                _ => return Err(error(site, Cause::Unknown(identifier(site)?))),
            }
        };
        if self.depth >= 64 {
            return Err(unsupported(site));
        }
        let mut local = Env::at(spec.position);
        local.inherit(env);
        self.depth += 1;
        let result = self.finish_action(region, local, spec, site, value);
        self.depth -= 1;
        result
    }
}
