//! §4.7. The annotation quantifies values, never the latent rows.
//! Its variables are bound outside the whole member (rank 1), so the body
//! and the public type use the same rigid ports, also inside a row.
//! Recursive calls open the values anew and share the rows of the stages.
use super::*;
use crate::effect::nominal::syntax::acts;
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

    // Complete signatures outside the scalar calling convention still
    // require rigid checking (§4.7), including a bare variable next to
    // an any or list parameter. Allocate binders before building either view.
    pub(in super::super) fn value_binders(
        &mut self,
        d: &Driver<'_>,
        f: &Definition,
    ) -> Option<HashMap<String, Id>> {
        let result = f.result.as_ref()?;
        if f.receiver.is_some() || !f.clauses.is_empty() {
            return None;
        }
        let mut names = smallvec::SmallVec::<[String; 2]>::new();
        let mut visit = |ty: &Node| {
            let mut walk = ty.preorder();
            while let Some(event) = walk.next() {
                let rowan::WalkEvent::Enter(part) = event else {
                    continue;
                };
                match part.kind() {
                    // Effect rows do not participate in completeness (§4.7).
                    K::BracketRow => walk.skip_subtree(),
                    K::TypeExpression => {
                        if let Some(token) = tokens(&part).next() {
                            if token.text() == "_" {
                                return None;
                            }
                            if token.kind() == K::SigilIdentifier {
                                // The head of a callback also binds its input.
                                // The output has a separate TypeExpression.
                                names.push(acts::variable(&part).ok()?);
                            }
                        }
                    }
                    K::TypeApplyArgument => {
                        let ty = part.parent()?;
                        if d.annotation_list_argument(&ty).is_err()
                            && d.option_column_argument(&ty).is_none()
                            && d.open_enum_parameter(&ty).is_none()
                            && !source::closed_scalar_enum_header(d, &ty)
                            && d.open_structure(&ty).is_none()
                            && d.mixed_structure(&ty).is_none()
                            && d.closed_structure_annotation(&ty).is_none()
                            && d.attached.aliases.applied_at(&ty).is_none()
                        {
                            return None;
                        }
                    }
                    _ => (),
                }
            }
            Some(())
        };
        for p in &f.params {
            if let Param::Pattern {
                node, effective, ..
            } = p
            {
                visit(&effective.open(node)?.annotation?)?;
            }
        }
        visit(result)?;
        if names.is_empty() {
            return None;
        }
        let mut binders = HashMap::new();
        for name in names {
            binders.entry(name).or_insert_with(|| self.quantified());
        }
        Some(binders)
    }

    pub(in super::super) fn signed_header(&mut self, root: Id) {
        self.signed.insert(root);
    }

    // A hole is private to the component. A result can refer to an
    // existing binder, rigid in a complete signature or inferred in a
    // partial header. It cannot introduce a fresh parameter.
    pub(in super::super) fn header_variable(
        &mut self,
        variables: &mut HashMap<String, Id>,
        key: Option<String>,
        input: bool,
    ) -> Option<Id> {
        match key {
            None => Some(self.port()),
            Some(name) if input => Some(*variables.entry(name).or_insert_with(|| self.port())),
            Some(name) => variables.get(&name).copied(),
        }
    }

    pub(in super::super) fn declare_signature(
        &mut self,
        scheme: &Rc<poly::Scheme>,
        params: &mut LexicalPorts,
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
    fn open(&self, g: &mut Graph, mut body: Option<&mut LexicalPorts>, recursive: bool) -> Id {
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
        let occurrence = if self.ports[value].annotated() {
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
