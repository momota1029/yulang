//! One traversal of the declaration bodies supplies the call graph,
//! unresolved dots, local inequalities and erased instruction drafts.
use std::collections::HashMap;

use super::{Action, Arg, Body, Clause, Definitions, Error, Parameter};
use crate::interval::{
    Base,
    Term::{self, Arr, Atom, Field, Hole},
    projection::Bounds,
};
use crate::mono::{
    Instr, Operand, Value,
    assemble::{Dot, Draft, Part},
};

pub(super) struct Group {
    pub names: Vec<u64>,
    pub captures: Vec<u64>,
    pub params: Vec<Term>,
    pub bounds: Vec<Bounds>,
    pub edges: Vec<Vec<usize>>,
    pub calls: Vec<Vec<Call>>,
    pub pending: Vec<Site>,
    pub registry: HashMap<String, Vec<(String, usize)>>,
    pub drafts: Vec<(u64, Draft)>,
}

pub(super) struct Call {
    pub target: usize,
    pub arg: Term,
    pub result: u64,
}

pub(super) struct Site {
    pub caller: usize,
    pub dot: Dot,
}

pub(super) fn build(ds: &Definitions) -> Result<Group, Error> {
    let (mut group, _) = indexed(ds)?;
    group
        .drafts
        .sort_unstable_by_key(|(name, _)| listing_key(*name));
    Ok(group)
}

pub(super) fn indexed(ds: &Definitions) -> Result<(Group, HashMap<u64, usize>), Error> {
    // Repeated names refer to the same definition, as for Lean's
    // functions indexed by Nat. Keep occurrences of each dot.
    let mut ids = HashMap::new();
    let mut names = vec![];
    for &name in &ds.names {
        ids.entry(name).or_insert_with(|| {
            names.push(name);
            names.len() - 1
        });
    }
    let mut group = Group {
        params: vec![],
        bounds: vec![],
        edges: vec![vec![]; names.len()],
        calls: (0..names.len()).map(|_| vec![]).collect(),
        registry: HashMap::new(),
        pending: vec![],
        drafts: vec![],
        names,
        captures: ds.captured.clone(),
    };
    let mut types = HashMap::new();
    let mut dots = vec![vec![]; group.names.len()];
    for (i, &name) in group.names.iter().enumerate() {
        let def = ds
            .declarations
            .get(&name)
            .ok_or(Error::MissingDefinition(name))?;
        let param = match &def.param {
            Parameter::Plain(t) => t.clone(),
            Parameter::Method(owner, key, t) => {
                group
                    .registry
                    .entry(key.clone())
                    .or_default()
                    .push((owner.clone(), i));
                Field(owner.clone(), Box::new(t.clone()))
            }
        };
        let mut cs = Vec::new();
        for clause in &def.extra {
            clause.expand(&mut cs);
        }
        if matches!(def.body, Body::IfZero(..)) {
            cs.push((param.clone(), Atom(Base::Int)));
        }
        let mut lower = |action: &Action| -> Result<Part, Error> {
            let a = match action {
                Action::Ret(a) | Action::Call(_, a) | Action::Dot(_, _, _, a) => a,
            };
            let (arg, value) = a.lower(&param, &mut cs);
            let (target, result, part) = match action {
                Action::Ret(_) => {
                    cs.push((arg, Hole(name)));
                    return Ok(Part::Ready(Instr::Ret(value)));
                }
                Action::Call(j, _) => (*j, name, Part::Ready(Instr::Call(*j, value))),
                Action::Dot(j, key, slot, _) => {
                    let next = types.len() as u64;
                    let argument_type = *types.entry(arg.clone()).or_insert(next);
                    let dot = Dot {
                        producer: *j,
                        key: key.clone(),
                        slot: *slot,
                        argument_type,
                    };
                    dots[i].push(dot.clone());
                    (*j, *slot, Part::Pending(dot, value))
                }
            };
            let target = *ids.get(&target).ok_or(Error::MissingTarget {
                caller: name,
                target,
            })?;
            group.edges[i].push(target);
            group.calls[i].push(Call {
                target,
                arg,
                result,
            });
            Ok(part)
        };
        let draft = match &def.body {
            Body::One(a) => Draft::One(lower(a)?),
            Body::IfZero(a, b) => Draft::IfZero(lower(a)?, lower(b)?),
        };
        group.drafts.push((name, draft));
        group.params.push(param);
        group.bounds.push(cs);
    }
    for name in &ds.names {
        let caller = ids[name];
        group
            .pending
            .extend(dots[caller].iter().cloned().map(|dot| Site { caller, dot }));
    }
    Ok((group, ids))
}

// Index.listing visits a node before its left and right children.
// Two bits per step reserve zero for the end of a sparse path.
fn listing_key(mut i: u64) -> u128 {
    let mut key = 0;
    let mut shift = 128;
    while i != 0 {
        i -= 1;
        shift -= 2;
        key |= u128::from(1 + (i & 1)) << shift;
        i >>= 1;
    }
    key
}

impl Clause {
    fn expand(&self, cs: &mut Bounds) {
        match self {
            Self::Le(a, b) => cs.push((a.clone(), b.clone())),
            Self::Same(i, j) => cs.extend([(Hole(*i), Hole(*j)), (Hole(*j), Hole(*i))]),
            Self::Within(i, lo, hi) => {
                cs.extend(lo.iter().map(|a| (a.clone(), Hole(*i))));
                cs.extend(hi.iter().map(|b| (Hole(*i), b.clone())));
            }
        }
    }
}

impl Arg {
    fn lower(&self, t: &Term, cs: &mut Bounds) -> (Term, Operand) {
        match self {
            Self::Input => (t.clone(), Operand::Input),
            Self::Literal(Value::Num(n)) => (Atom(Base::Int), Operand::Const(n.clone())),
            Self::Literal(Value::Bit(b)) => (Atom(Base::Bool), Operand::Const((*b).into())),
            Self::Dec => {
                cs.push((t.clone(), Atom(Base::Int)));
                (Atom(Base::Int), Operand::Pred)
            }
            Self::Pack(key, a) => {
                let (arg, op) = a.lower(t, cs);
                (Field(key.clone(), Box::new(arg)), op)
            }
            Self::Unpack(key, i) => {
                cs.push((t.clone(), Field(key.clone(), Box::new(Hole(*i)))));
                (Hole(*i), Operand::Input)
            }
        }
    }
}

pub(super) fn arrow(arg: Term, result: Term) -> Term {
    Arr(Box::new(arg), Box::new(result))
}
