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
    ) -> Option<(Rc<stored::Local>, impl Iterator<Item = Node> + use<>)> {
        let chain = super::super::super::super::expressions::strip(rhs).ok()?;
        let mut args = chain.children();
        let name = args.next()?;
        let literal = match name.kind() {
            K::LambdaExpression => Some(name.clone()),
            K::ParenthesizedExpression => {
                Some(one(&one(&name, K::OperatorChain).ok()?, K::LambdaExpression).ok()?)
            }
            K::IdentifierExpression => None,
            _ => return None,
        };
        let stages = || chain.children().skip(1);
        let template = if let Some(node) = literal {
            let prefix = bindings::values::lambda_prefix(&node, 0);
            self.fresh_prefix(prefix, 0, stages())?;
            Rc::new(self.lambda_template(&node, prefix)?)
        } else {
            let key = identifier(&name).ok()?;
            let template = if let Some(i) = self.params.get(&key) {
                self.g.locals.get(i)?.clone()
            } else {
                let value = self.d.global_at(self.position, &key, &name).ok()??;
                let def = value.row_definition()?;
                Rc::new(stored::Local {
                    scheme: def.inferred.get()?.clone(),
                    arguments: Vec::new(),
                    prefix: bindings::values::value_prefix(&def.params),
                    applied: 0,
                })
            };
            self.fresh_prefix(template.prefix, template.applied, stages())?;
            template
        };
        Some((template, args))
    }

    fn fresh_prefix(
        &self,
        prefix: ValuePrefix,
        supplied: usize,
        args: impl Iterator<Item = Node>,
    ) -> Option<()> {
        let mode = self.d.parameter_stages(prefix, supplied, args, |name| {
            !self
                .params
                .get(name)
                .is_some_and(|p| self.g.computations.contains_key(p))
        })?;
        (mode == Instantiation::Fresh).then_some(())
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
