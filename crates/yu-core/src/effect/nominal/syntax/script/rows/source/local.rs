//! §4.7. Open the quantified part of a local binding at each use.
use super::*;
use crate::inference::{Instantiation, ValuePrefix};

impl Source<'_, '_> {
    // Preserve the existing definition's quantifiers across a local
    // alias or a value prefix. Members of the current SCC have no
    // published scheme and keep their monomorphic ports.
    pub(super) fn local_template(
        &mut self,
        rhs: &Node,
    ) -> Option<(Rc<stored::Local>, std::vec::IntoIter<Node>)> {
        use bindings::values::{Application, Values, lambda_prefix, value_prefix};
        let call = Application::read(rhs)?;
        let scope = Values {
            driver: self.d,
            is_bound: &|name| {
                !self
                    .params
                    .get(name)
                    .is_some_and(|p| self.g.computations.contains_key(p))
            },
            named: &|key, head| {
                if let Some(i) = self.params.get(key) {
                    let local = self.g.locals.get(i)?;
                    Some((local.prefix, local.applied))
                } else {
                    let value = self.d.global_at(self.position, key, head).ok()??;
                    Some((self.d.remaining_prefix(value)?, 0))
                }
            },
        };
        let fresh = |prefix, applied| {
            (scope.apply(prefix, applied, &call.arguments)? == Instantiation::Fresh).then_some(())
        };
        let name = call.head;
        let template = match name.kind() {
            K::LambdaExpression => {
                let prefix = lambda_prefix(&name, 0);
                fresh(prefix, 0)?;
                Rc::new(self.lambda_template(&name, prefix)?)
            }
            K::IdentifierExpression => {
                let key = identifier(&name).ok()?;
                if let Some(i) = self.params.get(&key) {
                    let local = self.g.locals.get(i)?;
                    fresh(local.prefix, local.applied)?;
                    local.clone()
                } else {
                    let value = self.d.global_at(self.position, &key, &name).ok()??;
                    let (scheme, prefix) = if let Some(s) = self.d.stored.binding(value) {
                        (s.clone(), self.d.remaining_prefix(value)?)
                    } else {
                        let def = value.row_definition()?;
                        (def.inferred.get()?.clone(), value_prefix(&def.params))
                    };
                    fresh(prefix, 0)?;
                    Rc::new(stored::Local {
                        scheme,
                        arguments: Vec::new(),
                        prefix,
                        applied: 0,
                    })
                }
            }
            _ => return None,
        };
        Some((template, call.arguments.into_iter()))
    }

    // Lambda lift lexical values into inputs of the same scheme used
    // for declarations. At every use the inputs are connected back
    // to the original outer ports, without running any outer code.
    fn lambda_template(&mut self, node: &Node, prefix: ValuePrefix) -> Option<stored::Local> {
        if self.in_arm || self.marker.is_some() {
            return None;
        }
        let mut g = Graph::default();
        let mut params = HashMap::new();
        let mut inputs = Vec::new();
        let mut arguments = Vec::new();
        for name in bindings::free_names(node) {
            if params.contains_key(&name) {
                continue;
            }
            if let Some(&outer) = self.params.get(&name) {
                // A suspended computation has a separate forcing row.
                // Keep it in its owning graph, as for a local scheme.
                if self.g.computations.contains_key(&outer)
                    || self.g.locals.contains_key(&outer)
                    || self.g.general_empty.contains(&outer)
                {
                    return None;
                }
                let input = g.port();
                params.insert(name, input);
                inputs.push(input);
                arguments.push((outer, None));
            }
        }
        let mut dots = Vec::new();
        let locals = HashMap::new();
        let now = g.row();
        let mut source = Source {
            marker: None,
            d: self.d,
            params: &params,
            locals: &locals,
            g: &mut g,
            dots: &mut dots,
            position: self.position,
            in_arm: false,
            exit: None,
            owner: self.owner,
            schedule: self.schedule,
        };
        let mut root = source.expr(node, now)?;
        for input in inputs.into_iter().rev() {
            let latent = g.row();
            root = g.arrow(input, root, latent);
        }
        g.members.push(root);
        if !handler::resolve(self.d, &locals, &mut g, dots, self.schedule)?
            || g.selection_error.is_some()
            || !g.buffered.is_empty()
        {
            return None;
        }
        let scheme = Arc::new(g.generalize(root)?);
        self.g.plans.extend(g.plans);
        self.g.methods.extend(g.methods);
        self.g.display_sites.extend(g.display_sites);
        self.g.keyed_sites.extend(g.keyed_sites);
        Some(stored::Local {
            scheme,
            arguments,
            prefix,
            applied: 0,
        })
    }
}
