//! §5.8a. A dot can delimit its receiver, but only the completed receiver
//! row can justify that delimiter. Reserve the entry address first, then
//! install exactly one handler there or leave the direct path untouched.
use super::super::super::acts;
use super::*;
use crate::method::{Scope, Selection, Target};

#[derive(Clone)]
struct Pending {
    parent: u64,
    owner: String,
    pat: Node,
    body: Node,
    position: Option<usize>,
    answer: Option<usize>,
}

#[derive(Clone, Default)]
pub(super) struct Methods {
    pending: Vec<Pending>,
    functions: HashMap<u64, HashMap<String, Data>>,
    names: HashMap<String, u64>,
    scope: Scope,
    // Include parents caught by arms of a different act. They also need
    // the correct visibility mask if that handler is subsequently chosen.
    watched: Vec<Rc<Vec<u64>>>,
    bodies: Vec<Rc<Template>>,
    owners: Vec<String>,
    parents: Vec<u64>,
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
        answer: Option<usize>,
    ) {
        self.pending.push(Pending {
            parent,
            owner: owner.into(),
            pat,
            body,
            position,
            answer,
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
    pub(in super::super) fn method_names(&self) -> impl Iterator<Item = &str> {
        self.methods.names.keys().map(String::as_str)
    }

    pub(in super::super) fn has_method(&self, name: &str) -> bool {
        self.methods.names.contains_key(name)
    }

    pub(in super::super) fn has_method_at(&self, name: &str, site: &Node) -> bool {
        let Some(&id) = self.methods.names.get(name) else {
            return false;
        };
        self.methods.watched[id as usize].iter().any(|&parent| {
            self.methods
                .scope
                .effect_methods
                .contains_key(&(parent, id))
                && self.method_visible(parent, name, site)
        })
    }

    pub(in super::super) fn inferred_method(
        &self,
        name: &str,
        parents: impl Iterator<Item = u64>,
        site: &Node,
    ) -> Option<(usize, rows::Handler)> {
        let id = *self.methods.names.get(name)?;
        let visible = parents.filter(|&parent| self.method_visible(parent, name, site));
        match self.methods.scope.resolve(id, Some(&[]), visible) {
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
            answer,
        } in std::mem::take(&mut self.methods.pending)
        {
            let mut parts = pat.children().peekable();
            let id = parts
                .next_if(|n| n.kind() == K::IdentifierPattern)
                .ok_or_else(|| unsupported(&pat))?;
            let args = parts
                .next_if(|n| n.kind() == K::PatternCallTail)
                .ok_or_else(|| unsupported(&pat))?;
            let annotation = parts.next_if(|n| n.kind() == K::PatternTypeAnnotation);
            if parts.next().is_some() {
                return Err(unsupported(&pat));
            }
            let key = identifier(&id)?;
            if self.has_operation(parent, &key) || self.methods.lookup(parent, &key).is_some() {
                return Err(error(&id, Cause::Duplicate(key)));
            }
            let mut spec = if let (Some(slot), Some(out)) = (answer, annotation.as_ref()) {
                // §5.4. The shared fold checker verifies the same variable
                // on both sides and checks every arm before specialization.
                // A payload may reach the answer only from the declared slot.
                let resolve = |n: &Node| {
                    let label = identifier(n)?;
                    let i = self
                        .operation(&owner, &label, n)?
                        .ok_or_else(|| error(n, Cause::Unknown(label)))?;
                    let sig = &self.ops[i];
                    let simple = |ty| match ty {
                        Ty::Unit => Ok(acts::Ty::Unit),
                        Ty::Never => Ok(acts::Ty::Never),
                        Ty::Param(j) if j == slot => Ok(acts::Ty::Param),
                        _ => Err(unsupported(n)),
                    };
                    Ok(acts::Operation {
                        mark: sig.mark.clone(),
                        input: simple(sig.input)?,
                        output: simple(sig.output)?,
                    })
                };
                let param = acts::variable(&one(out, K::TypeExpression)?)?;
                let (_, row, block) =
                    acts::check_handler(resolve, &key, &param, &args, out, &body)?;
                // No fixed scalar conversion. Normal results, payloads and
                // resumptions now flow through the ordinary clause graph.
                let mut spec = self.scoped_arms(&block, &self.permission(&row)?, Some(&owner))?;
                spec.argument_row = Some(row);
                spec
            } else {
                let arg = bindings::Param::read(one(&args, K::Pattern)?);
                let result = annotation.map(|n| one(&n, K::TypeExpression)).transpose()?;
                self.handler(
                    &[arg],
                    &body,
                    result.as_ref(),
                    types,
                    Some(&owner),
                    &Default::default(),
                )?
                .ok_or_else(|| unsupported(&body))?
            };
            spec.position = position;
            let m = &mut self.methods;
            let name = *m.names.entry(key).or_insert_with(|| {
                m.watched.push(Rc::default());
                (m.watched.len() - 1) as u64
            });
            let watched = Rc::make_mut(&mut m.watched[name as usize]);
            watched.push(parent);
            watched.extend(
                spec.arms
                    .operations
                    .iter()
                    .map(|(id, _, _)| self.ops[*id].mark.parent),
            );
            m.scope
                .effect_methods
                .insert((parent, name), m.bodies.len() as u64);
            m.owners.push(owner);
            m.parents.push(parent);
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
        let parent = self.family(owner, site)?.0;
        if !self.method_visible(parent, key, site) {
            return None;
        }
        self.methods
            .lookup(parent, key)
            .map(|spec| Data::Handler(spec, None))
            .or_else(|| self.methods.functions.get(&parent)?.get(key).cloned())
    }

    pub(in super::super) fn companion(&self, owner: &str, key: &str, site: &Node) -> Option<&Data> {
        let parent = self.family(owner, site)?.0;
        if !self.method_visible(parent, key, site) {
            return None;
        }
        self.methods.functions.get(&parent)?.get(key)
    }
}

impl Driver<'_> {
    // An ordinary function in an act companion can take several strict
    // arguments. It has its own SCC and may install several different
    // handlers in its body. Only computation methods enter dot lookup.
    pub(in super::super) fn link_companions(&mut self) -> Check<()> {
        self.effects.catalog.link_methods(&self.types)?;
        let mut group = Vec::new();
        for (parent, binding, position) in std::mem::take(&mut self.effects.catalog.functions) {
            let (key, data) = self
                .binding(&mut Env::at(position), &binding, None)
                .map_err(|e| self.locate(&binding, e))?;
            let Data::Function(def) = &data else {
                return Err(unsupported(&binding));
            };
            group.push(def.clone());
            let cat = &mut self.effects.catalog;
            if cat.has_operation(parent, &key)
                || cat.methods.lookup(parent, &key).is_some()
                || cat
                    .methods
                    .functions
                    .entry(parent)
                    .or_default()
                    .insert(key.clone(), data)
                    .is_some()
            {
                return Err(error(&binding, Cause::Duplicate(key)));
            }
        }
        self.infer_rows(&mut group)
    }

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
            let Some(name) = spellings(&node.green())
                .find(|(kind, _)| *kind == K::Identifier)
                .filter(|(_, word)| self.effects.catalog.has_method_at(word, node))
                .and_then(|(_, word)| methods.names.get(word).copied())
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
        let spelling = identifier(site)?;
        let visible = self.effects.sends[region.start..]
            .iter()
            .filter(|q| !q.hidden.contains(&owner))
            .map(|q| catalog.ops[q.operation].mark.parent)
            .filter(|&parent| catalog.method_visible(parent, &spelling, site));
        // A default that can request the operation need not run in
        // this particular instance. Keep the SCC's chosen method.
        let selected = if let Some(&id) = self.decisions.method_plans.get(site) {
            id
        } else {
            match catalog.methods.scope.resolve(name, Some(&[]), visible) {
                Selection::Unique(Target::Effect(_, id)) => id as usize,
                Selection::Ambiguous => {
                    return Err(error(site, Cause::Ambiguous(identifier(site)?)));
                }
                _ => return Err(error(site, Cause::Unknown(identifier(site)?))),
            }
        };
        if !catalog.method_visible(catalog.methods.parents[selected], &spelling, site) {
            return Err(error(site, Cause::Unknown(spelling)));
        }
        if self.depth >= 64 {
            return Err(unsupported(site));
        }
        if let Some(facts) = &mut self.cps {
            facts.select(
                site,
                cps::Selection::Effect(catalog.methods.owners[selected].clone()),
            );
        }
        let spec = catalog.methods.bodies[selected].clone();
        let mut local = Env::at(spec.position);
        local.inherit(env);
        self.depth += 1;
        let result = self.finish_action(region, local, spec, site, value);
        self.depth -= 1;
        result
    }
}
