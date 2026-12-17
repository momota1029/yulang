//! Runtime objects of WindowByteData. Recursive links share their targets.
//! A binding holds an unevaluated job, so an unused argument cannot issue a request.
use super::{
    Boundary, Key, Program, Term, Word,
    shared::{Heap, Shared},
};
use crate::effect::stack::{Saved, Stack};

/// A suspension can be resumed in several ways without changing the original state.
pub enum Pulse<'p> {
    Done(Item<'p>),
    Request(Request<'p>),
    Step(State<'p>),
    Error,
    Abort(std::sync::Arc<str>),
}

pub enum Feed<'p> {
    Answer(Item<'p>),
    CallResult(Job<'p>),
    CallPayload(Job<'p>),
    CallResume(Job<'p>),
}

pub struct State<'p> {
    pub(super) focus: Work<'p>,
    pub(super) stack: Stack<Frame<'p>>,
}

/// Jobs are shared lexical entries. Position zero is always the nearest binding.
#[derive(Clone)]
pub struct Job<'p>(pub(super) Work<'p>);

impl<'p> Job<'p> {
    pub fn value(v: Item<'p>) -> Self {
        Self(Work::Value(v))
    }

    pub fn word(w: Word) -> Self {
        Self::value(Item::word(w))
    }

    pub fn start(self) -> State<'p> {
        State {
            focus: self.0,
            stack: Stack::default(),
        }
    }
}

pub struct Request<'p> {
    pub occurrence: super::Occurrence,
    pub payload: Item<'p>,
    pub(super) saved: Continuation<'p>,
}

/// Values and resumptions are immutable. Cloning an aggregate shares both children.
#[derive(Clone)]
pub struct Item<'p>(pub(super) Data<'p>);

impl<'p> Item<'p> {
    pub fn word(w: Word) -> Self {
        Self(Data::Leaf(w))
    }

    pub fn external(w: Word) -> Self {
        Self(Data::External(w))
    }

    pub fn abort() -> Self {
        Self(Data::Abort)
    }

    pub fn as_word(&self) -> Option<&Word> {
        match &self.0 {
            Data::Leaf(w) => Some(w),
            _ => None,
        }
    }

    pub fn as_pair(&self) -> Option<(&Self, &Self)> {
        match &self.0 {
            Data::Pair(pair) => Some((&pair.0, &pair.1)),
            _ => None,
        }
    }

    pub fn as_variant(&self) -> Option<(usize, &Self)> {
        match &self.0 {
            Data::Variant(i, x) => Some((*i, x)),
            _ => None,
        }
    }

    pub fn field(&self, label: usize) -> Option<&Self> {
        let mut x = self;
        while let Data::Record(i, pair) = &x.0 {
            if label == *i {
                return Some(&pair.0);
            }
            x = &pair.1;
        }
        None
    }
}

type Pair<'p> = Shared<'p, (Item<'p>, Item<'p>)>;
pub(super) type Continuation<'p> = Shared<'p, Saved<Frame<'p>>>;

#[derive(Clone)]
pub(super) enum Data<'p> {
    Leaf(Word),
    Pair(Pair<'p>),
    EmptyRecord,
    Record(usize, Pair<'p>),
    Variant(usize, Shared<'p, Item<'p>>),
    Closure(Addr<'p>, Env<'p>),
    Resume(Continuation<'p>),
    External(Word),
    Abort,
}

#[derive(Clone, Default)]
pub(super) struct Env<'p>(Option<Shared<'p, (Work<'p>, Env<'p>)>>);

impl<'p> Env<'p> {
    pub(super) fn cons(&self, heap: &Heap<'p>, x: Work<'p>) -> Self {
        Self(Some(heap.share((x, self.clone()))))
    }

    pub(super) fn get(&self, mut i: usize) -> Work<'p> {
        let mut p = self;
        while let Some(node) = &p.0 {
            if i == 0 {
                return node.0.clone();
            }
            p = &node.1;
            i -= 1;
        }
        Work::Stuck
    }
}

#[derive(Clone, Copy)]
pub(super) struct Addr<'p>(pub(super) &'p Term, pub(super) usize);

impl<'p> Addr<'p> {
    pub(super) fn root(term: &'p Term) -> Self {
        Self(term, term.cells().len() - 1)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Pc<'p>(pub(super) &'p Program, pub(super) usize);

impl<'p> Pc<'p> {
    pub(super) fn entry(code: &'p Program) -> Self {
        Self(code, code.entries().len() - 1)
    }
}

// Eval and calls install frames directly. A suspended task stores only
// the next instruction or result, even in a continuation or environment.
#[derive(Clone)]
pub(super) enum Work<'p> {
    Value(Item<'p>),
    // Only Emit constructs an Ask. It always starts raw with no saved stack.
    Ask(Key, Item<'p>),
    Eval(Addr<'p>, Env<'p>),
    Code(Pc<'p>, Env<'p>),
    Fix(Addr<'p>, Env<'p>),
    Stuck,
    Abort(Word),
}

#[derive(Clone)]
pub(super) enum Frame<'p> {
    Plain(Plain<'p>),
    Wall(Wall<'p>),
}

/// Deferred operands in a frame always come from the entry instruction and
/// therefore share one environment. No frame stores a decoded syntax tree.
#[derive(Clone)]
pub(super) enum Plain<'p> {
    Group(Pc<'p>, Env<'p>),
    Apply(Addr<'p>, Env<'p>),
    LetE(Addr<'p>, Env<'p>),
    Branch(Addr<'p>, Addr<'p>, Env<'p>),
    Left(Addr<'p>, Env<'p>),
    Right(Item<'p>),
    Fst,
    Snd,
    First(usize, Addr<'p>, Env<'p>),
    Rest(usize, Item<'p>),
    Field(usize),
    Variant(usize),
    Emit(Key),
    Resume(Continuation<'p>),
    Abort,
}

#[derive(Clone)]
pub(super) enum Wall<'p> {
    Boundary(&'p Boundary),
    Handle(Key, Addr<'p>, Addr<'p>, Env<'p>),
}
