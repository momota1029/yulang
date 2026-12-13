//! Direct checking of Link.Uses [] with scalar captures. A route
//! consumes exactly one signature per invocation, in source order.

use std::collections::HashMap;

use super::{
    Entry, Scalar, Value, infer,
    predict::{Expression, Statement},
};
use crate::interval::{
    Solution,
    exports::{Scheme, Table},
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Client {
    pub captured: HashMap<u64, Value>,
    pub body: Vec<Statement>,
    pub result: u64,
}

impl Client {
    pub fn infer(&self, exports: &Table<impl Scheme>) -> Option<(Vec<Entry>, Scalar, Solution)> {
        infer::select(exports, &self.body, |route| self.check(route))
    }

    pub fn check(&self, route: &[Entry]) -> Option<Scalar> {
        let mut env = Env::<Scalar>::new(&self.captured);
        let mut calls = route.iter();
        for stmt in &self.body {
            let (name, ty) = match stmt {
                Statement::Let(i, rhs) => (i, env.eval(rhs)?),
                // Without a bank of record functions every binding is
                // scalar, so a pending application cannot succeed.
                Statement::Unknown(_) => return None,
                Statement::Invoke(i, target, arg) => {
                    let (callee, input, output) = calls.next()?.parts();
                    if callee != *target || env.eval(arg)? != input {
                        return None;
                    }
                    (i, output)
                }
            };
            env.insert(*name, ty);
        }
        if calls.next().is_some() {
            return None;
        }
        env.get(self.result)
    }
}

/// Type checking and execution use the same lexical scope discipline.
/// Static interpretation never copies an arbitrary-precision literal.
pub(super) trait Semantics: Clone {
    fn literal(value: &Value) -> Self;
    fn add(self, rhs: impl FnOnce() -> Option<Self>) -> Option<Self>;
    fn zero(self) -> Option<Self>;
}

impl Semantics for Scalar {
    fn literal(value: &Value) -> Self {
        value.scalar()
    }

    fn add(self, rhs: impl FnOnce() -> Option<Self>) -> Option<Self> {
        (self == Self::Int && rhs()? == Self::Int).then_some(Self::Int)
    }

    fn zero(self) -> Option<Self> {
        (self == Self::Int).then_some(Self::Bool)
    }
}

pub(super) struct Env<'a, T> {
    captured: &'a HashMap<u64, Value>,
    locals: HashMap<u64, T>,
}

impl<'a, T: Semantics> Env<'a, T> {
    pub(super) fn new(captured: &'a HashMap<u64, Value>) -> Self {
        Self {
            captured,
            locals: HashMap::new(),
        }
    }

    pub(super) fn get(&self, name: u64) -> Option<T> {
        self.locals
            .get(&name)
            .cloned()
            .or_else(|| self.captured.get(&name).map(T::literal))
    }

    pub(super) fn insert(&mut self, name: u64, value: T) {
        self.locals.insert(name, value);
    }

    pub(super) fn eval(&mut self, expr: &Expression) -> Option<T> {
        match expr {
            Expression::Literal(value) => Some(T::literal(value)),
            Expression::Var(name) => self.get(*name),
            Expression::Zero(a) => self.eval(a)?.zero(),
            Expression::Add(a, b) => self.eval(a)?.add(|| self.eval(b)),
            Expression::Bind(name, rhs, body) => {
                let value = self.eval(rhs)?;
                let old = self.locals.insert(*name, value);
                let result = self.eval(body);
                if let Some(previous) = old {
                    self.locals.insert(*name, previous);
                } else {
                    self.locals.remove(name);
                }
                result
            }
        }
    }
}
