//! §4.7. The annotation quantifies values, never the latent rows.
//! Check the body with rigid variables. Recursive calls open the same
//! signature as the public member, sharing only the rows of its stages.
use super::*;
use poly::Slot;

pub(super) struct Signature {
    scheme: Rc<poly::Scheme>,
    rows: Box<[Id]>,
}

impl Graph {
    pub(in super::super) fn declare_signature(
        &mut self,
        scheme: &Rc<poly::Scheme>,
        params: &mut HashMap<String, Id>,
        now: Id,
    ) -> (Id, Id) {
        let rows = (0..scheme.args.len())
            .map(|i| {
                if i + 1 == scheme.args.len() {
                    now
                } else {
                    self.row()
                }
            })
            .collect();
        let signature = Rc::new(Signature {
            scheme: scheme.clone(),
            rows,
        });
        let result = signature.open(self, Some(params));
        let root = signature.open(self, None);
        self.signatures.insert(root, signature);
        (root, result)
    }

    pub(in super::super) fn reference(&mut self, root: Id) -> Id {
        let Some(signature) = self.signatures.get(&root).cloned() else {
            return root;
        };
        signature.open(self, None)
    }
}

impl Signature {
    fn open(&self, g: &mut Graph, mut body: Option<&mut HashMap<String, Id>>) -> Id {
        let mut inputs = Vec::with_capacity(self.rows.len());
        for arg in &self.scheme.args {
            let id = match arg.slot {
                Slot::Live(b) => g.scalar_annotation(b),
                Slot::Variable(i) if i < inputs.len() => inputs[i],
                Slot::Variable(_) if body.is_some() => {
                    // The declared result is checked by a flow to the promised
                    // port itself. No other value can escape via this boundary.
                    let boundary = g.port();
                    g.rigid(boundary)
                }
                Slot::Variable(_) => g.port(),
            };
            inputs.push(id);
            if let Some(names) = &mut body {
                names.insert(arg.name.clone(), id);
            }
        }
        let mut result = match self.scheme.result {
            Slot::Variable(i) => inputs[i],
            Slot::Live(b) => g.scalar_annotation(b),
        };
        if body.is_none() {
            for (input, &row) in inputs.into_iter().zip(&self.rows).rev() {
                result = g.arrow(input, result, row);
            }
        }
        result
    }
}

impl Graph {
    fn scalar_annotation(&mut self, base: Base) -> Id {
        let id = self.port();
        self.annotate(id, Bound::scalar(base));
        id
    }
}
