//! §3.2. Immutable chunks (Fresh.ScriptList). Concatenation shares both
//! operands. A consumer materializes a contiguous slice at most once per
//! root, even if aliases or several resumptions traverse the same list.
use super::{Slot, Value};
use crate::{
    fatal::{self, Exit},
    interval::Base,
    recursive::branch::Union,
};
use num_bigint::BigInt;
use std::{cell::OnceCell, fmt::Write, rc::Rc};

#[derive(Clone)]
pub(crate) struct Instruction {
    pub to: usize,
    pub cast: Option<Base>,
    pub op: Op,
}

#[derive(Clone)]
pub(crate) enum Op {
    Pack(Vec<usize>),
    Alias(usize),
    Range(usize, usize),
    Append(usize, usize),
    Select {
        test: usize,
        yes: usize,
        no: usize,
    },
    Read(usize, usize),
    Length(usize),
    Show(usize, bool),
    Replace {
        source: usize,
        index: usize,
        item: usize,
    },
}

impl Instruction {
    pub(super) fn valid(
        &self,
        mask: &impl Fn(usize) -> Option<Union>,
        list: &impl Fn(usize) -> bool,
    ) -> bool {
        let Some(out) = mask(self.to) else {
            return false;
        };
        if self
            .cast
            .is_some_and(|base| !list(self.to) || out != Union::atom(base))
        {
            return false;
        }
        let fits = |m: Union| {
            if self.cast.is_some() {
                m.is_subtype_of(out)
            } else {
                m.subset(out)
            }
        };
        let feeds = |i, vector| list(i) == vector && mask(i).is_some_and(fits);
        let int = Union::atom(Base::Int);
        let input = |i, ty| !list(i) && mask(i).is_some_and(|m| m.subset(ty));
        let sequence = |i| list(i) && mask(i).is_some();
        match &self.op {
            Op::Read(xs, key) => !list(self.to) && feeds(*xs, true) && input(*key, int),
            Op::Length(xs) => !list(self.to) && sequence(*xs) && int.subset(out),
            Op::Show(xs, _) => {
                !list(self.to) && sequence(*xs) && Union::atom(Base::Str).subset(out)
            }
            _ if !list(self.to) => false,
            Op::Alias(xs) => feeds(*xs, true),
            Op::Range(a, b) => fits(int) && input(*a, int) && input(*b, int),
            Op::Pack(xs) => xs.iter().all(|&i| feeds(i, false)),
            Op::Append(a, b) => feeds(*a, true) && feeds(*b, true),
            Op::Select { test, yes, no } => {
                input(*test, Union::atom(Base::Bool)) && feeds(*yes, true) && feeds(*no, true)
            }
            Op::Replace {
                source,
                index,
                item,
            } => feeds(*source, true) && input(*index, int) && feeds(*item, false),
        }
    }

    pub(super) fn execute(&self, cells: &[Slot]) -> Option<Exit<Slot>> {
        let values = |i: usize| Some(&cells.get(i)?.atom()?.value);
        let number = |i| match values(i)? {
            Value::Num(n) => Some(n),
            _ => None,
        };
        let list = |i: usize| match cells.get(i)? {
            Slot::List(xs) => Some(xs),
            _ => None,
        };
        let result = match &self.op {
            Op::Alias(xs) => Slot::List(list(*xs)?.clone()),
            Op::Pack(xs) => Slot::List(List::leaf(
                xs.iter()
                    .map(|i| values(*i).cloned())
                    .collect::<Option<_>>()?,
            )),
            Op::Range(a, b) => {
                let mut x = number(*a)?.clone();
                let end = number(*b)?;
                let mut out = Vec::new();
                while &x <= end {
                    out.push(Value::Num(x.clone()));
                    x += 1;
                }
                Slot::List(List::leaf(out))
            }
            Op::Append(a, b) => Slot::List(list(*a)?.append(list(*b)?)?),
            Op::Select { test, yes, no } => {
                let Value::Bit(flag) = values(*test)? else {
                    return None;
                };
                Slot::List(list(if *flag { *yes } else { *no })?.clone())
            }
            Op::Read(xs, key) => {
                return Some(
                    fatal::index(list(*xs)?.slice(), number(*key)?)
                        .map(|v| Slot::scalar(v.clone())),
                );
            }
            Op::Length(xs) => Slot::scalar(Value::Num(BigInt::from(list(*xs)?.len()))),
            Op::Show(xs, debug) => {
                let mut out = String::from("[");
                for (i, x) in list(*xs)?.slice().iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ")
                    }
                    match x {
                        Value::Text(s) if *debug => write!(out, "{s:?}").ok()?,
                        _ => write!(out, "{x}").ok()?,
                    }
                }
                out.push(']');
                Slot::scalar(Value::Text(out.into()))
            }
            Op::Replace {
                source,
                index,
                item,
            } => {
                let xs = list(*source)?.slice();
                let key = number(*index)?;
                if let Exit::Abort(msg) = fatal::index(xs, key) {
                    return Some(Exit::Abort(msg));
                }
                let mut copy = xs.to_vec();
                copy[usize::try_from(key).ok()?] = values(*item)?.clone();
                Slot::List(List::leaf(copy))
            }
        };
        let result = match (self.cast, result) {
            (Some(ty), Slot::List(xs)) => Slot::List(xs.convert(ty)?),
            (_, result) => result,
        };
        Some(Exit::Return(result))
    }
}

#[derive(Clone, Default)]
pub(super) struct List(Option<Rc<Node>>);

enum Node {
    Leaf(Box<[Value]>),
    Link {
        len: usize,
        left: List,
        right: List,
        flat: OnceCell<Box<[Value]>>,
    },
}

impl List {
    fn leaf(items: Vec<Value>) -> Self {
        Self((!items.is_empty()).then(|| Rc::new(Node::Leaf(items.into_boxed_slice()))))
    }

    fn len(&self) -> usize {
        match self.0.as_deref() {
            None => 0,
            Some(Node::Leaf(xs)) => xs.len(),
            Some(Node::Link { len, .. }) => *len,
        }
    }

    fn append(&self, other: &Self) -> Option<Self> {
        if self.0.is_none() {
            return Some(other.clone());
        }
        if other.0.is_none() {
            return Some(self.clone());
        }
        let len = self.len().checked_add(other.len())?;
        Some(Self(Some(Rc::new(Node::Link {
            len,
            left: self.clone(),
            right: other.clone(),
            flat: OnceCell::new(),
        }))))
    }

    fn convert(self, target: Base) -> Option<Self> {
        // A monomorphic annotation fixes the element representation at
        // construction. All aliases then observe the same widening.
        if !matches!(target, Base::Rat | Base::Float) {
            return Some(self);
        }
        let items = self.slice();
        if items.iter().all(|x| x.kind() == target) {
            return Some(self);
        }
        Some(Self::leaf(
            items
                .iter()
                .map(|v| v.clone().convert(target))
                .collect::<Option<_>>()?,
        ))
    }

    fn slice(&self) -> &[Value] {
        match self.0.as_deref() {
            None => &[],
            Some(Node::Leaf(xs)) => xs,
            Some(Node::Link { len, flat, .. }) => flat.get_or_init(|| {
                let mut out = Vec::with_capacity(*len);
                let mut pending = vec![self];
                while let Some(chunk) = pending.pop() {
                    match chunk.0.as_deref() {
                        None => (),
                        Some(Node::Leaf(xs)) => out.extend_from_slice(xs),
                        Some(Node::Link { left, right, .. }) => {
                            pending.push(right);
                            pending.push(left)
                        }
                    }
                }
                debug_assert_eq!(out.len(), *len);
                out.into_boxed_slice()
            }),
        }
    }
}

// A long chain of appends must not use the native stack to release it.
// Stop at a shared subtree. Its last owner will reclaim it later.
impl Drop for List {
    fn drop(&mut self) {
        let Some(mut node) = self.0.take() else {
            return;
        };
        let mut todo = Vec::new();
        loop {
            if let Ok(Node::Link {
                mut left,
                mut right,
                ..
            }) = Rc::try_unwrap(node)
            {
                if let Some(r) = right.0.take() {
                    todo.push(r)
                }
                if let Some(l) = left.0.take() {
                    node = l;
                    continue;
                }
            }
            let Some(next) = todo.pop() else { return };
            node = next;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn skewed_shared_chunks_materialize_once_and_release_iteratively() {
        let mut xs = List::default();
        let item = List::leaf(vec![Value::Bit(true)]);
        for _ in 0..50_000 {
            xs = xs.append(&item).unwrap();
        }
        let alias = xs.clone();
        assert_eq!(xs.len(), 50_000);
        assert!(xs.slice().iter().all(|x| matches!(x, Value::Bit(true))));
        assert!(std::ptr::eq(xs.slice(), alias.slice()));
    }
}
