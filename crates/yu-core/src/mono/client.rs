//! Direct checking of Link.Uses [] with scalar captures. A route
//! consumes exactly one signature per invocation, in source order.

use std::collections::HashMap;

use super::{
    Entry, Scalar, infer,
    predict::{Expression, Statement},
};
use crate::interval::{Solution, exports::Exports};
use serde::Deserialize;

#[derive(Debug, Deserialize)]
pub struct Client {
    pub captured: HashMap<u64, Scalar>,
    pub body: Vec<Statement>,
    pub result: u64,
}

impl Client {
    pub fn infer(&self, exports: &Exports) -> Option<(Vec<Entry>, Scalar, Solution)> {
        infer::select(exports, &self.body, |route| self.check(route))
    }

    pub fn check(&self, route: &[Entry]) -> Option<Scalar> {
        let mut env = Env {
            captured: &self.captured,
            locals: HashMap::new(),
        };
        let mut calls = route.iter();
        for stmt in &self.body {
            let (name, ty) = match stmt {
                Statement::Let(i, rhs) => (i, env.check(rhs)?),
                // Without a bank of record functions every binding is
                // scalar, so a pending application cannot succeed.
                Statement::Unknown(_) => return None,
                Statement::Invoke(i, target, arg) => {
                    let (callee, input, output) = calls.next()?.parts();
                    if callee != *target || env.check(arg)? != input {
                        return None;
                    }
                    (i, output)
                }
            };
            env.locals.insert(*name, ty);
        }
        if calls.next().is_some() {
            return None;
        }
        env.get(self.result)
    }
}

struct Env<'a> {
    captured: &'a HashMap<u64, Scalar>,
    locals: HashMap<u64, Scalar>,
}

impl Env<'_> {
    fn get(&self, name: u64) -> Option<Scalar> {
        self.locals
            .get(&name)
            .or_else(|| self.captured.get(&name))
            .copied()
    }

    fn check(&mut self, expr: &Expression) -> Option<Scalar> {
        use Scalar::{Bool, Int};
        match expr {
            Expression::Int => Some(Int),
            Expression::Bool => Some(Bool),
            Expression::Var(name) => self.get(*name),
            Expression::Zero(a) => (self.check(a)? == Int).then_some(Bool),
            Expression::Add(a, b) => {
                (self.check(a)? == Int && self.check(b)? == Int).then_some(Int)
            }
            Expression::Bind(name, rhs, body) => {
                let ty = self.check(rhs)?;
                let old = self.locals.insert(*name, ty);
                let result = self.check(body);
                if let Some(ty) = old {
                    self.locals.insert(*name, ty);
                } else {
                    self.locals.remove(name);
                }
                result
            }
        }
    }
}
