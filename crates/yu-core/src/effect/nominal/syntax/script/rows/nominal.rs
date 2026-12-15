//! §4.5. Recover constraints from the ordered compiler's verified
//! signatures. Both front ends use the same parameter order, flows and
//! generalization. Neither a private tag nor a nullary dummy is a value.
use super::super::super::declarations;
use super::*;
use crate::recursive::branch::Signature;
use exports::Projection;

impl Scheme {
    pub(in super::super) fn nominal(
        projection: &Projection,
        types: &declarations::Scope,
        code: &Program,
    ) -> Option<Self> {
        let mut g = Graph::default();
        let (input, output) = match projection {
            Projection::Function(i) => {
                let (owner, columns) = code.named_result(*i)?;
                let (_, parameters) = columns.split_first()?;
                if parameters.len() != types.layout(owner).0 || parameters.is_empty() {
                    return None;
                }
                let input = g.port();
                let mut items = Vec::with_capacity(parameters.len());
                for &column in parameters {
                    let item = g.port();
                    g.signature_edge(Some(input), item, column);
                    items.push(item);
                }
                (
                    input,
                    g.enumeration(owner, types.enum_name(owner), &items, true),
                )
            }
            Projection::Consumer(plan) => {
                let owner = plan.owner();
                let arity = types.layout(owner).0;
                if arity == 0 {
                    return None;
                }
                let items = (0..arity).map(|_| g.port()).collect::<Vec<_>>();
                let output = g.port();
                for (target, parameter) in plan.payloads() {
                    g.signature_edge(parameter.map(|i| items[i]), output, code.signature(target)?);
                }
                (
                    g.enumeration(owner, types.enum_name(owner), &items, false),
                    output,
                )
            }
            _ => return None,
        };
        let latent = g.row();
        let root = g.arrow(input, output, latent);
        if !g.solve()? {
            return None;
        }
        g.generalize(root)
    }
}

impl Graph {
    fn signature_edge(&mut self, input: Option<Id>, output: Id, s: Signature) {
        let bound = |scalars| Bound {
            scalars,
            ..Bound::default()
        };
        self.supply(output, bound(s.lower));
        if let Some(i) = input {
            if s.upper.canonical() != Union::ALL.canonical() {
                self.require(i, bound(s.upper));
            }
            if s.forwards {
                self.flow(i, output);
            }
        }
    }

    // One port per type parameter, including those absent from this
    // constructor. Two variants may refer to the same parameter.
    pub(super) fn enumeration(
        &mut self,
        owner: usize,
        name: &str,
        items: &[Id],
        provided: bool,
    ) -> Id {
        let (kind, args) = if let [only] = items {
            (Nominal::Enum(owner), *only)
        } else {
            let args = self.port();
            self.product(
                args,
                items
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| (Field::Index(i), v))
                    .collect(),
                provided,
            );
            (Nominal::MultiEnum(owner), args)
        };
        self.variant(
            Head {
                owner: kind,
                name: name.into(),
                layout: None,
            },
            args,
            provided,
        )
    }
}
