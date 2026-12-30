//! §3.1, §6.3. Carry one numeric representation to every operation
//! in a shared demand. The original argument slots stay unchanged.
use super::*;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, Copy)]
pub(in super::super) enum Site {
    Operation(u32),
    Call(u32, usize),
    Lexical(u32, usize),
}

impl Graph {
    // Each actual opening has its own dictionary, even for lexical
    // aliases. Probing an unused template never creates a call site.
    pub(super) fn operator_call(
        &mut self,
        before: usize,
        head: &Node,
        site: impl Fn(u32, usize) -> Site,
    ) {
        let offset = head.text_range().start().into();
        for (slot, &(carrier, _, _)) in self.operators[before..].iter().enumerate() {
            self.operator_sites
                .edit()
                .entry(carrier)
                .or_default()
                .push(site(offset, slot));
        }
    }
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

// Source-level parameter names are for checked Script calls. A register
// operand instead names a written argument, a capture or an earlier slot.
// No inference port, argument value or runtime register escapes.
pub(in super::super) type Plan = Arc<[Demand]>;

#[derive(Clone, Debug)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(in super::super) enum Operand {
    Argument(usize, Arc<str>),
    Capture(Arc<str>),
    Quotient(usize),
}

#[derive(Debug)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(in super::super) struct Demand {
    pub inputs: Vec<Operand>,
    direct: bool,
    pub lower: Union,
    pub sites: Vec<Site>,
}

fn pattern_name(node: &Node) -> Option<String> {
    let head = node
        .first_child()
        .filter(|h| h.kind() == K::IdentifierPattern)?;
    identifier(&head).ok()
}

impl Scheme {
    pub(super) fn function_numbers(&self, f: &Definition, captures: &[Option<&str>]) -> Plan {
        let receiver = f.receiver.as_ref().map(|_| None);
        self.operator_plan(
            captures,
            receiver.into_iter().chain(f.params.iter().map(|p| match p {
                Param::Pattern { node, .. } => pattern_name(node),
                _ => None,
            })),
        )
    }

    pub(super) fn lambda_numbers(&self, node: &Node, captures: &[Option<&str>]) -> Plan {
        self.operator_plan(
            captures,
            lambda::parameters(node).map(|param| match param {
                lambda::Parameter::Name(t) => Some(t.text().to_owned()),
                lambda::Parameter::Pattern(n) => pattern_name(&n),
            }),
        )
    }

    fn operator_plan(
        &self,
        captures: &[Option<&str>],
        formals: impl Iterator<Item = Option<String>>,
    ) -> Plan {
        let mut names = HashMap::new();
        let mut ty = &self.ty;
        // Lifting adds arrows in front of, never among, the written
        // arguments. Indirect and delayed captures still consume an arrow.
        let prefix = captures
            .iter()
            .map(|x| x.map(|n| Operand::Capture(n.into())));
        let args = formals
            .enumerate()
            .map(|(i, x)| x.map(|n| Operand::Argument(i, n.into())));
        for operand in prefix.chain(args) {
            let Ty::Arrow(input, _, rest) = ty else { break };
            if let (Ty::Input(i, _), Some(value)) = (&**input, operand) {
                names.insert(*i, value);
            }
            ty = rest;
        }
        self.arithmetic
            .iter()
            .enumerate()
            .map(|(slot, d)| {
                let inputs: Vec<_> = d
                    .inputs
                    .iter()
                    .filter_map(|i| names.get(i).cloned())
                    .collect();
                // Div.out is an associated result. Its predicted bound
                // can guide a checked operation but is not a direct
                // input witness for a lexical or still pending use.
                let direct = inputs.iter().all(|i| !matches!(i, Operand::Quotient(_)));
                let sites = d
                    .sites
                    .iter()
                    .copied()
                    .filter(|s| direct || !matches!(s, Site::Lexical(..)))
                    .collect();
                if let Some((out, _)) = d.output {
                    names.insert(out, Operand::Quotient(slot));
                }
                Demand {
                    inputs,
                    direct,
                    lower: d.lower.scalars,
                    sites,
                }
            })
            .collect()
    }
}

impl Driver<'_> {
    pub(in super::super) fn function_numbers(&mut self, f: &Definition, local: &mut Env) {
        if let Some(s) = f.inferred.get() {
            if s.arithmetic.is_empty()
                || (local.numeric.is_none() && !s.arithmetic.iter().any(|d| d.sites.len() > 1))
            {
                return;
            }
            self.decisions
                .numbers
                .entry(f.body.clone())
                .or_insert_with(|| s.function_numbers(f, &[]));
        }
        self.activate_numbers(&f.body, local);
    }

    pub(in super::super) fn activate_numbers(&mut self, body: &Node, local: &mut Env) {
        let Some(demands) = self.decisions.numbers.get(body) else {
            return;
        };
        if local.numeric.is_none() && !demands.iter().any(|d| d.sites.len() > 1) {
            return;
        }
        let mut quotients = smallvec::SmallVec::<[Union; 4]>::new();
        for (slot, demand) in demands.iter().enumerate() {
            let incoming = local
                .numeric
                .as_ref()
                .and_then(|p| p.parameters.get(&slot))
                .copied();
            let bound = demand
                .inputs
                .iter()
                .filter_map(|input| match input {
                    Operand::Capture(name) | Operand::Argument(_, name) => {
                        local.get(name).and_then(Data::upper_tag).map(Union::atom)
                    }
                    Operand::Quotient(i) => quotients.get(*i).copied(),
                })
                .chain(incoming.map(Union::atom))
                .fold(demand.lower, Union::lub);
            quotients.push(bound.lub(Union::atom(Base::Rat)));
            if (demand.sites.len() > 1 || incoming.is_some())
                && let Some(w @ (Base::Float | Base::Rat)) = bound.sole_atom()
            {
                let plan = Rc::make_mut(local.numeric.get_or_insert_with(Default::default));
                for &site in &demand.sites {
                    match site {
                        Site::Operation(pos) => {
                            plan.operations.insert(
                                pos,
                                Choice {
                                    target: w,
                                    direct: demand.direct,
                                },
                            );
                        }
                        Site::Call(pos, idx) | Site::Lexical(pos, idx) => {
                            Rc::make_mut(plan.calls.entry(pos).or_default())
                                .parameters
                                .insert(idx, w);
                        }
                    }
                }
            }
        }
        if let Some(capture) = &mut self.cps
            && local
                .numeric
                .as_ref()
                .is_some_and(|n| !n.operations.is_empty() || !n.calls.is_empty())
        {
            capture.numeric(body, demands);
        }
    }
}
