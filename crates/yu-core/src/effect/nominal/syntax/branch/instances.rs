//! A primitive operator in a unary expression may depend on its
//! argument. Instantiate it at a known scalar input before the SCC
//! solver commits the default integer operator. No argument evaluation
//! is duplicated. General calls, unknown shapes and recursion stay in
//! the ordinary graph.
use super::super::script::Scheme;
use super::{Expr, Function, Node, Projection};
use crate::{
    interval::Base,
    recursive::branch::{Op, Union},
};
use std::{collections::HashMap, sync::Arc};

// Query the original functions by their resolved indices. Keep the
// demand stack off the native stack, even for long chains of aliases.
// A pending key reads as None, so a recursive cycle stays with the
// ordinary SCC compiler. Each retry has resolved a new dependency.
fn resolve<K: Copy + Eq + std::hash::Hash, V: Clone>(
    cache: &mut HashMap<K, Option<V>>,
    key: K,
    mut build: impl FnMut(K, &mut dyn FnMut(K) -> Option<V>) -> Option<V>,
) -> Option<V> {
    if let Some(v) = cache.get(&key) {
        return v.clone();
    }
    let mut work = vec![key];
    cache.insert(key, None);
    while let Some(&target) = work.last() {
        let mut missing = None;
        let result = build(target, &mut |k| match cache.get(&k) {
            Some(v) => v.clone(),
            None => {
                missing = Some(k);
                None
            }
        });
        if let Some(k) = missing {
            cache.insert(k, None);
            work.push(k);
        } else {
            cache.insert(target, result);
            work.pop();
        }
    }
    cache[&key].clone()
}

fn unary(rest: &[Function], i: usize) -> Option<&Expr> {
    let f = rest.get(i.checked_sub(1)?)?;
    (f.bindings.is_empty() && matches!(f.body, Expr::Binary(..) | Expr::Read(0) | Expr::Call(..)))
        .then_some(&f.body)
}

// Even the default integer image can call a second function on a
// non-integer, e.g. half (half x). Plan those calls against original
// bodies, independently of any other requested specialization.
fn promotes(e: &Expr) -> bool {
    match e {
        Expr::Binary(Op::Div, ..) => true,
        Expr::Binary(_, a, b) => promotes(a) || promotes(b),
        Expr::Call(_, arg) => promotes(arg),
        Expr::Literal(v) => matches!(v.kind(), Base::Rat | Base::Float | Base::Str),
        _ => false,
    }
}

pub(super) fn specialize(
    functions: &mut Vec<Function>,
    sites: &mut Vec<Node>,
    exposed: &mut [(String, Projection)],
) {
    let (entry, rest) = functions.split_first_mut().expect("script entry");
    if rest.is_empty() {
        return;
    }
    let mut schemes = HashMap::new();
    for (_, projection) in exposed {
        if let Projection::Function(i) = projection
            && let Some(scheme) = resolve(&mut schemes, *i, |id, lookup| {
                let body = unary(rest, id)?;
                if let Expr::Call(next, arg) = body {
                    let scheme: Arc<Scheme> = lookup(*next)?;
                    let mut input = arg.as_ref();
                    if scheme.preserves_parameter() {
                        while let Expr::Call(f, x) = input
                            && Arc::ptr_eq(&scheme, &lookup(*f)?)
                        {
                            input = x;
                        }
                    }
                    if matches!(input, Expr::Read(0)) {
                        return Some(scheme);
                    }
                }
                Scheme::arithmetic_body(body, lookup).map(Arc::new)
            })
        {
            *projection = Projection::Open(scheme);
        }
    }
    let mut cache = HashMap::new();
    let mut added = Vec::new();
    let mut defaults = Vec::new();
    let mut invoke = |target: &mut usize, arg: Base| {
        let (id, ty) = resolve(&mut cache, (*target, arg), |(original, input), lookup| {
            let body = unary(rest, original)?;
            if matches!(body, Expr::Read(0)) {
                return Some((original, input));
            }
            let mut body = body.clone();
            let mut changed = false;
            let result = inspect(&mut body, &[Some(input)], &mut |next, x| {
                let (id, ty) = lookup((*next, x))?;
                changed |= *next != id;
                *next = id;
                Some(ty)
            })?;
            if input == Base::Int {
                if changed {
                    defaults.push((original, body));
                }
                return Some((original, result));
            }
            let id = 1 + rest.len() + added.len();
            added.push(Function {
                bindings: vec![],
                body,
            });
            sites.push(sites[original].clone());
            Some((id, result))
        })?;
        *target = id;
        Some(ty)
    };
    let widening = rest
        .iter()
        .any(|f| f.bindings.is_empty() && promotes(&f.body));
    let mut slots = Vec::with_capacity(entry.bindings.len() + 1);
    slots.push(None);
    for x in &mut entry.bindings {
        let ty = inspect(x, &slots, &mut |i, t| match t {
            Base::Rat | Base::Float | Base::Str => invoke(i, t),
            Base::Int if widening => invoke(i, t),
            _ => None,
        });
        slots.push(ty);
    }
    if widening {
        for i in 1..=rest.len() {
            if matches!(unary(rest, i), Some(Expr::Call(..) | Expr::Binary(..))) {
                let mut id = i;
                invoke(&mut id, Base::Int);
            }
        }
    }
    for (id, body) in defaults {
        rest[id - 1].body = body;
    }
    functions.extend(added);
}

// Certify only exact domains. In particular, the join of branches with
// different representations is not a known runtime tag.
fn inspect(
    e: &mut Expr,
    slots: &[Option<Base>],
    invoke: &mut impl FnMut(&mut usize, Base) -> Option<Base>,
) -> Option<Base> {
    Some(match e {
        Expr::Read(i) => {
            let arg = (*slots.get(*i)?)?;
            // Slot zero is unknown in the entry and fixed in an instance.
            if *i == 0 && arg != Base::Int {
                *e = Expr::Ascribe(Union::atom(arg), Box::new(Expr::Read(0)));
            }
            arg
        }
        Expr::Literal(x) => x.kind(),
        Expr::Call(f, x) => {
            let arg = inspect(x, slots, invoke)?;
            invoke(f, arg)?
        }
        Expr::Binary(op, a, b) => {
            let x = inspect(a, slots, invoke);
            let y = inspect(b, slots, invoke);
            let (x, y) = (x?, y?);
            let input = if x.below(y) {
                y
            } else if y.below(x) {
                x
            } else {
                return None;
            };
            match op {
                Op::Eq | Op::Greater | Op::Less => Base::Bool,
                Op::Div if input == Base::Int => Base::Rat,
                Op::Real(_) | Op::Rational(_) => return None,
                _ => input,
            }
        }
        Expr::Branch(c, a, b) => {
            inspect(c, slots, invoke);
            let x = inspect(a, slots, invoke);
            let y = inspect(b, slots, invoke);
            (x == y).then_some(x)??
        }
        Expr::Display(x) | Expr::Format(_, x) => {
            inspect(x, slots, invoke);
            Base::Str
        }
        Expr::Ascribe(ty, x) => {
            inspect(x, slots, invoke);
            ty.widening()
                .filter(|&b| *ty == Union::atom(b))
                .or_else(|| (*ty == Union::atom(Base::Str)).then_some(Base::Str))?
        }
        _ => return None,
    })
}
