//! Open caller slots share the same interval solution. Only the
//! representation of the inputs identifies a monomorphic instance.
use super::{Cause, Diagnostic, Function, Problem, Solution, Term, runtime};
use crate::{
    interval::{Base, View},
    mono::Scalar,
};
use std::collections::HashMap;

/// Caller-owned slot numbers, in declaration and argument order.
/// The same number anywhere in the batch denotes the same unknown.
pub struct Site {
    pub params: Vec<u64>,
    pub args: Vec<u64>,
    pub target: u64,
}

#[derive(Debug)]
pub struct Instances {
    pub solution: Solution,
    pub images: Vec<runtime::Image>,
    /// In site order. None means the witness needs a representation
    /// outside the current scalar ABI. The typing still succeeded.
    pub routes: Vec<Option<usize>>,
}

impl Function {
    /// Solve every open call before emitting any code. Identical
    /// parameter and argument vectors share one image even when the
    /// result expectations differ (CaseTable.Instances.sharing).
    pub fn infer(&self, sites: &[Site], mut problem: Problem) -> Result<Instances, Diagnostic> {
        let plan = &self.plan;
        for site in sites {
            self.check_arity(site.params.len(), site.args.len())?;
            let target = Term::Hole(site.target);
            for (&i, &used) in site
                .params
                .iter()
                .zip(&plan.params)
                .chain(site.args.iter().zip(&plan.args))
            {
                if used {
                    problem.inequalities.push((Term::Hole(i), target.clone()));
                }
            }
            plan.fixed.constrain(&mut problem, target);
        }
        let solution = problem
            .prepare()
            .ok_or_else(|| self.diagnostic(Cause::InconsistentTypes))?;
        let mut images = Vec::new();
        let mut routes = Vec::with_capacity(sites.len());
        let mut keys = HashMap::<Vec<Scalar>, usize>::new();
        let mut key = Vec::with_capacity(plan.params.len() + plan.args.len());
        'calls: for site in sites {
            key.clear();
            for &slot in site.params.iter().chain(&site.args) {
                match solution.get(slot).view() {
                    View::Atom(Base::Int) => key.push(Scalar::Int),
                    View::Atom(Base::Bool) => key.push(Scalar::Bool),
                    _ => {
                        routes.push(None);
                        continue 'calls;
                    }
                }
            }
            let index = if let Some(&index) = keys.get(&key) {
                index
            } else {
                let (params, args) = key.split_at(plan.params.len());
                let index = images.len();
                images.push(self.emit(params, args));
                keys.insert(key.clone(), index);
                index
            };
            routes.push(Some(index));
        }
        Ok(Instances {
            solution,
            images,
            routes,
        })
    }
}
