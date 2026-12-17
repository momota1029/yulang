//! WindowByteControl.search. Each window has one real or implicit wall.
//! A missed handler remains on the continuation. A hit drops just its wall.
use super::{
    Boundary, Key, Runtime,
    control::{self, Command as C},
    data::{Data, Frame, Item, Pulse, Request, State, Wall, Work},
};
use crate::effect::stack::{Saved, Stack};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::BTreeMap;

/// A sparse signed vector. An absent coordinate means zero. Unprotection
/// below zero must remain visible to later boundaries at the same scope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Occurrence {
    pub key: Key,
    weights: BTreeMap<usize, BigInt>,
}

impl Occurrence {
    pub fn weights(&self) -> &BTreeMap<usize, BigInt> {
        &self.weights
    }

    pub fn visible(&self) -> bool {
        self.weights.is_empty()
    }

    fn cross(&mut self, wall: &Boundary) {
        let (scope, permission, delta) = match wall {
            Boundary::Protect(i, p) => (*i, p, 1i32),
            Boundary::Release(i, p) => (*i, p, -1i32),
        };
        if permission.allows(self.key.0) {
            return;
        }
        let w = self.weights.entry(scope).or_default();
        *w += delta;
        if w.is_zero() {
            self.weights.remove(&scope);
        }
    }
}

impl<'p> Runtime<'p> {
    pub(super) fn dispatch(
        &self,
        key: Key,
        payload: Item<'p>,
        mut stack: Stack<Frame<'p>>,
    ) -> Pulse<'p> {
        let mut occurrence = Occurrence {
            key,
            weights: BTreeMap::new(),
        };
        let mut saved = Saved::default();
        while let Some(window) = stack.cut() {
            let edge = window.first();
            let captures =
                matches!(edge,Frame::Wall(Wall::Handle(k,..)) if *k==key && occurrence.visible());
            match (control::dispatch(edge.wall(), captures), edge) {
                (C::Catch, Frame::Wall(Wall::Handle(_, _, arm, env))) => {
                    let k = self.heap.share(window.inside(&saved));
                    let env = env
                        .cons(&self.heap, Work::Value(Item(Data::Resume(k))))
                        .cons(&self.heap, Work::Value(payload));
                    return Pulse::Step(State {
                        focus: Work::Eval(*arm, env),
                        stack,
                    });
                }
                (C::Transform, Frame::Wall(Wall::Boundary(b))) => occurrence.cross(b),
                (C::Forward, _) => (),
                _ => return Pulse::Error,
            }
            saved = saved.cons(window);
        }
        Pulse::Request(Request {
            occurrence,
            payload,
            saved: self.heap.share(saved),
        })
    }
}
