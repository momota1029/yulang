//! §3.1, §6.3. Carry one numeric representation to every operation
//! in a shared demand. The original argument slots stay unchanged.
use super::*;

#[derive(Debug, Clone, Copy)]
pub(in super::super) enum Site {
    Operation(u32),
    Call(u32, usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super) struct Choice {
    pub(in super::super) target: Base,
    pub(in super::super) direct: bool,
}

#[derive(Clone, Default, PartialEq, Eq)]
pub(in super::super) struct Selection {
    pub(in super::super) operations: HashMap<u32, Choice>,
    pub(in super::super) calls: HashMap<u32, Rc<Selection>>,
    parameters: HashMap<usize, Base>,
    pub(in super::super) received: Option<Received>,
}

impl Scheme {
    fn operator_parameters(&self, f: &Definition, mut visit: impl FnMut(Id, usize, &str)) {
        let mut ty = &self.ty;
        if f.receiver.is_some()
            && let Ty::Arrow(_, _, rest) = ty
        {
            ty = rest;
        }
        for (index, param) in f.params.iter().enumerate() {
            let Ty::Arrow(input, _, rest) = ty else { break };
            if let Ty::Input(i, _) = &**input
                && let Param::Pattern { node, .. } = param
                && let Some(head) = node
                    .first_child()
                    .filter(|h| h.kind() == K::IdentifierPattern)
                && let Ok(name) = identifier(&head)
            {
                visit(*i, index + usize::from(f.receiver.is_some()), &name);
            }
            ty = rest;
        }
    }

    pub(in super::super) fn specialize_operators(&self, f: &Definition, local: &mut Env) {
        if local.numeric.is_none() && !self.arithmetic.iter().any(|d| d.sites.len() > 1) {
            return;
        }
        let mut actual = HashMap::new();
        self.operator_parameters(f, |id, _, name| {
            if let Some(base) = local.get(name).and_then(Data::upper_tag) {
                actual.insert(id, Bound::scalar(base));
            }
        });
        let mut outputs = std::collections::HashSet::new();
        for (slot, demand) in self.arithmetic.iter().enumerate() {
            let incoming = local
                .numeric
                .as_ref()
                .and_then(|p| p.parameters.get(&slot))
                .copied();
            let bound = demand
                .inputs
                .iter()
                .filter_map(|i| actual.get(i))
                .copied()
                .chain(incoming.map(Bound::scalar))
                .fold(demand.lower, Bound::join);
            // An earlier Div.out is a dictionary bound. It is not a
            // direct witness for an operand still waiting on a cycle.
            let direct = !demand.inputs.iter().any(|i| outputs.contains(i));
            if let Some((out, _)) = demand.output {
                outputs.insert(out);
                actual.insert(out, bound.join(Bound::scalar(Base::Rat)));
            }
            if (demand.sites.len() > 1 || incoming.is_some())
                && let Some(w @ (Base::Float | Base::Rat)) = bound.scalars.sole_atom()
            {
                let plan = Rc::make_mut(local.numeric.get_or_insert_with(Default::default));
                for &site in &demand.sites {
                    match site {
                        Site::Operation(pos) => {
                            plan.operations.insert(pos, Choice { target: w, direct });
                        }
                        Site::Call(pos, idx) => {
                            Rc::make_mut(plan.calls.entry(pos).or_default())
                                .parameters
                                .insert(idx, w);
                        }
                    }
                }
            }
        }
    }
}

// The independent backend receives the solved incidence relation.
// No inference variable, argument value or runtime register escapes.
#[derive(Clone, Copy, Debug)]
pub(in super::super) enum Operand {
    Argument(usize),
    Quotient(usize),
}

#[derive(Debug)]
pub(in super::super) struct Demand {
    pub inputs: Vec<Operand>,
    pub lower: Union,
    pub sites: Vec<Site>,
}

impl Scheme {
    pub(in super::super) fn numeric_demands(&self, f: &Definition) -> Vec<Demand> {
        let mut names = HashMap::new();
        self.operator_parameters(f, |id, i, _| {
            names.insert(id, Operand::Argument(i));
        });
        self.arithmetic
            .iter()
            .enumerate()
            .map(|(slot, d)| {
                let inputs = d
                    .inputs
                    .iter()
                    .filter_map(|i| names.get(i).copied())
                    .collect();
                if let Some((out, _)) = d.output {
                    names.insert(out, Operand::Quotient(slot));
                }
                Demand {
                    inputs,
                    lower: d.lower.scalars,
                    sites: d.sites.clone(),
                }
            })
            .collect()
    }
}
