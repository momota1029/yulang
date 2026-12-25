//! §4.7. The annotation quantifies values, never the latent rows.
//! Its variables are bound outside the whole member (rank 1), so the body
//! and the public type use the same rigid ports, also inside a row.
//! Recursive calls open the values anew and share the rows of the stages.
use super::*;
use poly::Slot;

pub(super) struct Signature {
    scheme: Rc<poly::Scheme>,
    rows: Box<[Id]>,
    actions: Box<[Option<Id>]>,
    // The rigid port of the variable first written at each argument.
    variables: Box<[Option<Id>]>,
}

impl Graph {
    pub(in super::super) fn bind_named_value(&mut self, occurrence: Id, value: Id) {
        self.flow(occurrence, value);
        self.flow(value, occurrence);
        self.named_values.insert(occurrence, value);
    }

    pub(in super::super) fn declare_signature(
        &mut self,
        scheme: &Rc<poly::Scheme>,
        params: &mut HashMap<String, Id>,
        now: Id,
        d: &Driver<'_>,
    ) -> Check<(Id, Id)> {
        let actions = scheme
            .args
            .iter()
            .map(|a| {
                a.row
                    .clone()
                    .map(|row| {
                        let grant = d.computation_grant(row)?;
                        let action = self.row();
                        self.grants.insert(action, grant);
                        Ok(action)
                    })
                    .transpose()
            })
            .collect::<Check<_>>()?;
        let rows = (0..scheme.args.len())
            .map(|i| {
                if i + 1 == scheme.args.len() {
                    now
                } else {
                    self.row()
                }
            })
            .collect();
        let variables = scheme
            .args
            .iter()
            .enumerate()
            .map(|(at, a)| match a.slot {
                Slot::Variable(i) if i == at => Some(self.quantified()),
                _ => None,
            })
            .collect();
        let signature = Rc::new(Signature {
            scheme: scheme.clone(),
            rows,
            actions,
            variables,
        });
        let result = signature.open(self, Some(params), false);
        let root = signature.open(self, None, false);
        self.signatures.insert(root, signature);
        self.signed.insert(root);
        Ok((root, result))
    }

    pub(in super::super) fn live_variables(&self, root: Id) -> bool {
        self.signatures.get(&root).is_some_and(|s| {
            s.variables
                .iter()
                .flatten()
                .any(|id| self.live.contains(id))
        })
    }

    pub(in super::super) fn reference(&mut self, root: Id) -> Id {
        let Some(signature) = self.signatures.get(&root).cloned() else {
            return root;
        };
        signature.open(self, None, true)
    }
}

impl Signature {
    fn open(
        &self,
        g: &mut Graph,
        mut body: Option<&mut HashMap<String, Id>>,
        recursive: bool,
    ) -> Id {
        let mut inputs = Vec::with_capacity(self.rows.len());
        for ((arg, action), variable) in self
            .scheme
            .args
            .iter()
            .zip(&self.actions)
            .zip(&self.variables)
        {
            let id = match (arg.slot, *variable) {
                (Slot::Live(b), _) => g.scalar_annotation(b),
                (Slot::Variable(_), Some(rigid)) if recursive => g.instance(rigid),
                (Slot::Variable(_), Some(rigid)) => rigid,
                (Slot::Variable(i), None) => inputs[i],
            };
            inputs.push(id);
            if let Some(names) = &mut body {
                let port = g.bind_action(id, *action);
                if action.is_some() {
                    g.written_computation_inputs.insert(port);
                }
                names.insert(arg.name.clone(), port);
            }
        }
        let mut result = match self.scheme.result {
            Slot::Variable(i) => inputs[i],
            Slot::Live(b) => g.scalar_annotation(b),
        };
        if body.is_none() {
            for ((input, &row), &action) in
                inputs.into_iter().zip(&self.rows).zip(&self.actions).rev()
            {
                let input = g.bind_action(input, action);
                result = g.arrow(input, result, row);
            }
        }
        result
    }
}

impl Graph {
    // Grant and forcing information belong to an occurrence, even
    // when another input or the result shares its value type.
    fn bind_action(&mut self, value: Id, action: Option<Id>) -> Id {
        let Some(action) = action else { return value };
        let occurrence = if self.ports[value].annotated {
            value
        } else {
            let occurrence = self.port();
            self.bind_named_value(occurrence, value);
            occurrence
        };
        self.computations.insert(occurrence, action);
        occurrence
    }

    fn scalar_annotation(&mut self, base: Base) -> Id {
        let id = self.port();
        self.annotate(id, Bound::scalar(base));
        id
    }
}
