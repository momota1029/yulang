//! A primitive operator in a unary expression may depend on its
//! argument. Instantiate it at a known scalar input before the SCC
//! solver commits the default integer operator. No argument evaluation
//! is duplicated. General calls, unknown shapes and recursion stay in
//! the ordinary graph.
use super::{Expr, Function, Node};
use crate::{
    interval::Base,
    recursive::branch::{Op, Union},
};
use std::collections::HashMap;

pub(super) fn specialize(functions: &mut Vec<Function>, sites: &mut Vec<Node>) {
    let (entry, rest) = functions.split_first_mut().expect("script entry");
    if rest.is_empty() {
        return;
    }
    let mut cache = HashMap::new();
    let mut added = Vec::new();
    let mut invoke = |target: &mut usize, arg: Base| {
        if !matches!(arg, Base::Rat | Base::Float | Base::Str) {
            return None;
        }
        let (id, ty) = *cache.entry((*target, arg)).or_insert_with(|| {
            let f = &rest[*target - 1];
            if !f.bindings.is_empty() || !matches!(f.body, Expr::Binary(..) | Expr::Read(0)) {
                return (*target, None);
            }
            if matches!(f.body, Expr::Read(0)) {
                return (*target, Some(arg));
            }
            let mut body = f.body.clone();
            let result = inspect(&mut body, &[Some(arg)], &mut |_, _| None);
            if result.is_none() {
                return (*target, result);
            }
            let id = 1 + rest.len() + added.len();
            added.push(Function {
                bindings: vec![],
                body,
            });
            sites.push(sites[*target].clone());
            (id, result)
        });
        *target = id;
        ty
    };
    let mut slots = Vec::with_capacity(entry.bindings.len() + 1);
    slots.push(None);
    for x in &mut entry.bindings {
        let ty = inspect(x, &slots, &mut invoke);
        slots.push(ty);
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
            if *i == 0 {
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
