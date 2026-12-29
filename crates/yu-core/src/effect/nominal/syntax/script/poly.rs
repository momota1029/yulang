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
    pub result_needs_value: bool,
}

pub(super) struct Input {
    pub name: String,
    pub slot: Slot,
    pub row: Option<Node>,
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
        Self::header(params, result, types, false)
    }

    // Complete signatures over computations participate in the same
    // rigid-value check as strict signatures. Their arguments must still
    // reach the handler unevaluated, so they use the ordinary emitter.
    pub(super) fn with_actions(
        f: &Definition,
        types: &super::super::declarations::Scope,
    ) -> Check<Option<Self>> {
        if f.receiver.is_some()
            || !f.params.iter().any(|p| {
                matches!(
                    p,
                    Param::Pattern {
                        computation: true,
                        ..
                    }
                )
            })
        {
            return Ok(None);
        }
        Self::header(&f.params, f.result.as_ref(), types, true)
    }

    fn header(
        params: &[Param],
        result: Option<&Node>,
        types: &super::super::declarations::Scope,
        actions: bool,
    ) -> Check<Option<Self>> {
        let Some(result) = result else {
            return Ok(None);
        };
        if result
            .children()
            .any(|p| !actions || p.kind() != K::BracketRow)
        {
            return Ok(None);
        }
        let variable = acts::variable(result).ok();
        let mut result_needs_value = false;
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
            let row = rows::annotation(&ty);
            if ty.children().any(|p| !actions || p.kind() != K::BracketRow) {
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
                let is_result = Some(&key) == variable.as_ref();
                let first = *variables.entry(key).or_insert(index);
                // The type has one binder, but the returned value can come
                // from either occurrence. Only a unique origin can be erased.
                result_needs_value |= first != index && is_result;
                Slot::Variable(first)
            } else if let Ok(key) = identifier(&ty)
                && let Some(b) = types.aliases.primitive_at(&ty, &key)
            {
                Slot::Live(b)
            } else {
                return Ok(None);
            };
            args.push(Input { name, slot, row });
        }
        if variables.is_empty() {
            return Ok(None);
        }
        let result = if let Some(key) = variable {
            Slot::Variable(*variables.get(&key).ok_or_else(|| mismatch(result))?)
        } else if let Ok(name) = identifier(result)
            && let Some(b) = types.aliases.primitive_at(result, &name)
        {
            Slot::Live(b)
        } else {
            return Ok(None);
        };
        Ok(Some(Self {
            args,
            result,
            result_needs_value,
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
        bound_at: apply::BoundAt,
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
                    .insert(param.name.as_str().into(), Data::Abstract(id))
                    .ok_or_else(|| unsupported(site))?;
                if matches!(scheme.result,Slot::Variable(j) if i==j) {
                    origin = Some((id, actual));
                }
            }
        }
        let value = self.function_body(f, local, bound_at, site)?;
        match (origin, value) {
            (_, v @ Data::Never(_)) => Ok(v),
            (Some((i, x)), Data::Abstract(j)) if i == j => Ok(x),
            (Some(_), _) => Err(mismatch(&f.body)),
            (None, v) => self.expect(v, f.result.as_ref().unwrap(), &f.body),
        }
    }
}
