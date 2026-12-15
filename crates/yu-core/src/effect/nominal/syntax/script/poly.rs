//! §4.2 and §4.7. A complete value signature opens a fresh variable
//! at each application. Its body must work without observing the value.
//! ScriptPoly.forget only removes the value after evaluation.
use super::super::{acts, children};
use super::{
    bindings::{Definition, Param},
    *,
};

pub(super) struct Scheme {
    pub entry: std::cell::OnceCell<usize>,
    pub args: Vec<Input>,
    pub result: Slot,
}

pub(super) struct Input {
    pub name: String,
    pub slot: Slot,
}

impl Input {
    pub fn live(&self) -> Option<Base> {
        match self.slot {
            Slot::Live(b) => Some(b),
            Slot::Variable(_) => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Slot {
    Live(Base),
    Variable(usize),
}

impl Scheme {
    pub fn read(
        params: &[Param],
        result: Option<&Node>,
        types: &super::super::declarations::Scope,
    ) -> Check<Option<Self>> {
        let Some(result) = result else {
            return Ok(None);
        };
        if result.first_child().is_some() {
            return Ok(None);
        }
        let variable = acts::variable(result).ok();
        let mut projection = None;
        let mut variables = HashMap::new();
        let mut seen = std::collections::HashSet::new();
        let mut args = Vec::with_capacity(params.len());
        for (index, param) in params.iter().enumerate() {
            let Param::Pattern { node, .. } = param else {
                return Ok(None);
            };
            let Ok([id, ann]) = children(node, [K::IdentifierPattern, K::PatternTypeAnnotation])
            else {
                return Ok(None);
            };
            let ty = one(&ann, K::TypeExpression)?;
            if ty.first_child().is_some() {
                return Ok(None);
            }
            let Ok(name) = identifier(&id) else {
                return Ok(None);
            };
            if name == "_" || matches!(name.as_str(), "true" | "false") {
                return Ok(None);
            }
            if !seen.insert(name.clone()) {
                return Err(error(&id, Cause::Duplicate(name)));
            }
            let slot = if let Ok(key) = acts::variable(&ty) {
                // A direct abstract result needs a unique origin. Shared
                // input types with a choice of origins require a join.
                if Some(&key) == variable.as_ref() && projection.replace(index).is_some() {
                    return Err(unsupported(result));
                }
                Slot::Variable(*variables.entry(key).or_insert(index))
            } else if let Ok(key) = identifier(&ty)
                && let Some(b) = types.aliases.primitive(&key)
            {
                Slot::Live(b)
            } else {
                return Ok(None);
            };
            args.push(Input { name, slot });
        }
        if variables.is_empty() {
            return Ok(None);
        }
        let result = if variable.is_some() {
            Slot::Variable(projection.ok_or_else(|| mismatch(result))?)
        } else if let Ok(name) = identifier(result)
            && let Some(b) = types.aliases.primitive(&name)
        {
            Slot::Live(b)
        } else {
            return Ok(None);
        };
        Ok(Some(Self {
            args,
            result,
            entry: Default::default(),
        }))
    }
}

impl Driver<'_> {
    pub(super) fn abstract_body(
        &mut self,
        scheme: &Scheme,
        f: &Definition,
        mut local: Env,
        bound_at: Option<usize>,
        site: &Node,
    ) -> Check<Data> {
        if let Some(index) = scheme.entry.get() {
            return self.call_shared(*index, scheme, &local, site);
        }
        let mut origin = None;
        for (i, param) in scheme.args.iter().enumerate() {
            if param.live().is_none() {
                let id = self.effects.next_local;
                self.effects.next_local += 1;
                let actual = local
                    .names
                    .insert(param.name.clone(), Data::Abstract(id))
                    .ok_or_else(|| unsupported(site))?;
                if matches!(scheme.result,Slot::Variable(j) if i==j) {
                    origin = Some((id, actual));
                }
            }
        }
        let value = self.function_body(f, &mut local, bound_at, site)?;
        match (origin, value) {
            (_, v @ Data::Never(_)) => Ok(v),
            (Some((i, x)), Data::Abstract(j)) if i == j => Ok(x),
            (Some(_), _) => Err(mismatch(&f.body)),
            (None, v) => self.expect(v, f.result.as_ref().unwrap(), &f.body),
        }
    }
}
