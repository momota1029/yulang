//! ArgumentSites.lookup_exact. Keep syntax beside its one complete
//! application, in the same order. Never cache an argument's treatment.
use super::*;
use std::{borrow::Cow, cell::OnceCell, ops::Deref};

pub(in super::super) struct Operands {
    nodes: smallvec::SmallVec<[Node; 2]>,
    // The first node is the head. Most singletons need no table at all.
    reads: OnceCell<Box<[OnceCell<Read>]>>,
}

enum Read {
    Single(Node),
    Call(Box<Arguments>),
}

impl Deref for Operands {
    type Target = [Node];

    fn deref(&self) -> &[Node] {
        &self.nodes
    }
}

impl Operands {
    pub(in super::super) fn new(nodes: smallvec::SmallVec<[Node; 2]>) -> Self {
        Self {
            nodes,
            reads: OnceCell::new(),
        }
    }

    pub(in super::super) fn at(&self, i: usize) -> Site<'_> {
        let rows = self
            .reads
            .get_or_init(|| (1..self.nodes.len()).map(|_| OnceCell::new()).collect());
        Site {
            tail: &self.nodes[i],
            row: Some(&rows[i - 1]),
        }
    }
}

pub(in super::super) struct Site<'a> {
    pub(super) tail: &'a Node,
    row: Option<&'a OnceCell<Read>>,
}

impl<'a> Site<'a> {
    pub(in super::super) fn fresh(tail: &'a Node) -> Self {
        Self { tail, row: None }
    }

    pub(in super::super) fn single(&self) -> Check<Node> {
        let Some(row) = self.row else {
            return single(self.tail);
        };
        if let Some(Read::Single(arg)) = row.get() {
            #[cfg(test)]
            HITS.update(|n| n + 1);
            return Ok(arg.clone());
        }
        let arg = single(self.tail)?;
        let _ = row.set(Read::Single(arg.clone()));
        Ok(arg)
    }

    pub(in super::super) fn arguments(&self) -> Check<Cow<'a, Arguments>> {
        let Some(row) = self.row else {
            return Arguments::read(self.tail).map(Cow::Owned);
        };
        if row.get().is_none() {
            let call = Arguments::read(self.tail)?;
            let _ = row.set(Read::Call(Box::new(call)));
        } else {
            #[cfg(test)]
            HITS.update(|n| n + 1);
        }
        match row.get() {
            Some(Read::Call(args)) => Ok(Cow::Borrowed(args)),
            _ => Arguments::read(self.tail).map(Cow::Owned),
        }
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static HITS: std::cell::Cell<usize> = const {std::cell::Cell::new(0)};
}

#[derive(Clone, Copy)]
pub(in super::super) enum View<'a> {
    Saved(&'a Operands),
    Plain(&'a [Node]),
}

impl<'a> View<'a> {
    pub(in super::super) fn nodes(self) -> &'a [Node] {
        match self {
            Self::Saved(operands) => operands,
            Self::Plain(ns) => ns,
        }
    }

    pub(in super::super) fn at(self, i: usize) -> Site<'a> {
        match self {
            Self::Saved(operands) => operands.at(i),
            Self::Plain(ns) => Site::fresh(&ns[i]),
        }
    }
}

#[test]
fn repeated_calls_read_syntax_once_and_apply_current_arguments() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "my pass f x = f x\nmy inc x = x+1\nmy twice x = x*2\nsay: (pass inc 2,pass twice 3)",
        "my pass f x = f(x)\nmy inc x = x+1\nmy twice x = x*2\nsay: (pass inc 2,pass twice 3)",
        "my combine {x = 10} y = x+y\nmy go x = (combine(x=x,1),combine(x+3))\nsay: (go 4,go 8)",
    ] {
        HITS.set(0);
        let (script, _) = lib.inspect_at(src.into(), None).unwrap();
        assert!(HITS.get() > 0, "{src}");
        let mut out = Vec::new();
        script.run(&mut out, 65536).unwrap();
        let expected = if src.contains("combine") {
            "((5, 17), (9, 21))"
        } else {
            "(3, 6)"
        };
        assert_eq!(std::str::from_utf8(&out).unwrap().trim(), expected);
    }
}
