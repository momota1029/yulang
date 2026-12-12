//! The scalar client of Fresh.Mono.fast. A call's argument depends
//! on earlier bindings. All constraints from later uses intersect in
//! the two bits of its output mask. Shared type captures require a
//! separate joint check, as in Local.validateFirst.

use std::collections::HashMap;

use super::{
    Entry, Scalar,
    client::{Client, Env},
    infer,
    predict::{Expression, Profile, Statement},
};
use crate::interval::{
    Solution,
    exports::{Scheme, Table},
};

pub(super) fn resolve(
    client: &Client,
    exports: &Table<impl Scheme>,
    independent: bool,
) -> Option<(Vec<Entry>, Scalar, Solution)> {
    let mut profiles = HashMap::new();
    let (route, output) = candidate(client, &mut profiles, |s| {
        infer::solve(exports, &[s]).is_some()
    })?;
    if independent {
        return Some((route, output, Solution::unconstrained()));
    }
    if let Some(witness) = infer::solve(exports, &route) {
        return Some((route, output, witness));
    }
    // A shared capture made the first candidate impossible. Reuse all
    // singleton answers, and never retry the rejected full candidate.
    infer::with_probes(
        exports,
        &client.body,
        |s| {
            let i = s.parts().0;
            profiles[&i].matching(i, None).any(|entry| entry == s)
        },
        |r| if r == route { None } else { client.check(r) },
    )
}

/// Probe each distinct callee at most four times, including ambiguous
/// callees. The reconstruction order matches Link.signatures.
fn candidate(
    client: &Client,
    profiles: &mut HashMap<u64, Profile>,
    mut probe: impl FnMut(Entry) -> bool,
) -> Option<(Vec<Entry>, Scalar)> {
    let mut needs = Needs::default();
    needs.0.insert(client.result, Mask::ANY);
    let mut outputs = Vec::new();
    for stmt in client.body.iter().rev() {
        match stmt {
            Statement::Unknown(_) => return None,
            Statement::Let(i, rhs) => {
                let m = needs.take(*i);
                needs.before(rhs, m)?;
            }
            Statement::Invoke(i, j, arg) => {
                let m = needs.take(*i);
                let offer = profiles
                    .entry(*j)
                    .or_insert_with(|| Profile::query(*j, &mut probe));
                let mut input = Mask(0);
                for entry in offer.matching(*j, None) {
                    let (_, a, b) = entry.parts();
                    if m.allows(b) {
                        input.0 |= Mask::one(a).0;
                    }
                }
                needs.before(arg, input)?;
                outputs.push(m);
            }
        }
    }
    drop(needs);

    let mut env = Env::<Scalar>::new(&client.captured);
    let mut route = Vec::with_capacity(outputs.len());
    for stmt in &client.body {
        let (name, ty) = match stmt {
            Statement::Unknown(_) => return None,
            Statement::Let(i, rhs) => (*i, env.eval(rhs)?),
            Statement::Invoke(i, j, arg) => {
                let input = env.eval(arg)?;
                let m = outputs.pop()?;
                let choice = profiles[j]
                    .matching(*j, Some(input))
                    .find(|s| m.allows(s.parts().2))?;
                route.push(choice);
                (*i, choice.parts().2)
            }
        };
        env.insert(name, ty);
    }
    Some((route, env.get(client.result)?))
}

#[derive(Clone, Copy)]
struct Mask(u8);

impl Mask {
    const NUMBER: Self = Self(1);
    const ANY: Self = Self(3);

    fn one(ty: Scalar) -> Self {
        match ty {
            Scalar::Int => Self::NUMBER,
            Scalar::Bool => Self(2),
        }
    }

    fn allows(self, ty: Scalar) -> bool {
        self.0 & Self::one(ty).0 != 0
    }
}

#[derive(Default)]
struct Needs(HashMap<u64, Mask>);

impl Needs {
    fn take(&mut self, i: u64) -> Mask {
        self.0.remove(&i).unwrap_or(Mask::ANY)
    }

    fn before(&mut self, expr: &Expression, m: Mask) -> Option<()> {
        if m.0 == 0 {
            return None;
        }
        match expr {
            Expression::Literal(v) => m.allows(v.scalar()).then_some(()),
            Expression::Var(i) => {
                // An unbound read is rejected by Env::eval on the forward pass.
                let slot = self.0.entry(*i).or_insert(Mask::ANY);
                slot.0 &= m.0;
                (slot.0 != 0).then_some(())
            }
            Expression::Zero(a) => {
                m.allows(Scalar::Bool).then_some(())?;
                self.before(a, Mask::NUMBER)
            }
            Expression::Add(a, b) => {
                m.allows(Scalar::Int).then_some(())?;
                self.before(b, Mask::NUMBER)?;
                self.before(a, Mask::NUMBER)
            }
            Expression::Bind(i, a, b) => {
                let outer = self.0.remove(i);
                self.before(b, m)?;
                let inner = self.take(*i);
                if let Some(prev) = outer {
                    self.0.insert(*i, prev);
                }
                self.before(a, inner)
            }
        }
    }
}

#[cfg(test)]
mod tests;
