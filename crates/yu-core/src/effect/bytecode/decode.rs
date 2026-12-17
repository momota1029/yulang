//! Control.unpack and Control.update. The tag determines the command,
//! the remaining operands describe data that command may read.
use super::{
    Boundary, Key, Op, Runtime, Word,
    control::{self, Command as C, TermTag as T},
    data::{Addr, Data, Env, Item, Plain, Wall, Work},
};

enum Operands<'p> {
    Slot(usize),
    Word(&'p Word),
    Empty,
    One(Addr<'p>),
    Two(Addr<'p>, Addr<'p>),
    Three(Addr<'p>, Addr<'p>, Addr<'p>),
    Label(usize, Addr<'p>),
    Field(usize, Addr<'p>, Addr<'p>),
    Request(Key, Addr<'p>),
    Barrier(&'p Boundary, Addr<'p>),
    Handler(Key, Addr<'p>, Addr<'p>, Addr<'p>),
}

fn fetch<'p>(Addr(term, pc): Addr<'p>) -> (T, Operands<'p>) {
    use Operands as D;
    let at = |i| Addr(term, i);
    match term.cells()[pc] {
        Op::Var(i) => (T::Var, D::Slot(i)),
        Op::Lit(ref x) => (T::Lit, D::Word(x)),
        Op::Lam(x) => (T::Lam, D::One(at(x))),
        Op::App(x, y) => (T::App, D::Two(at(x), at(y))),
        Op::LetE(x, y) => (T::LetE, D::Two(at(x), at(y))),
        Op::Branch(c, x, y) => (T::Branch, D::Three(at(c), at(x), at(y))),
        Op::Pair(x, y) => (T::Pair, D::Two(at(x), at(y))),
        Op::Fst(x) => (T::Fst, D::One(at(x))),
        Op::Snd(x) => (T::Snd, D::One(at(x))),
        Op::EmptyRecord => (T::EmptyRecord, D::Empty),
        Op::Record(i, x, r) => (T::Record, D::Field(i, at(x), at(r))),
        Op::Field(i, x) => (T::Field, D::Label(i, at(x))),
        Op::Variant(i, x) => (T::Variant, D::Label(i, at(x))),
        Op::Request(k, x) => (T::Request, D::Request(k, at(x))),
        Op::Boundary(ref b, x) => (T::Boundary, D::Barrier(b, at(x))),
        Op::Handler(k, x, r, a) => (T::Handler, D::Handler(k, at(x), at(r), at(a))),
    }
}

impl<'p> Runtime<'p> {
    pub(super) fn enter(&self, addr: Addr<'p>, env: Env<'p>) -> Work<'p> {
        use Operands as D;
        let (tag, operands) = fetch(addr);
        let frame = |child, wait| self.frame(Work::Eval(child, env.clone()), wait);
        let seal =
            |child, wall| Work::Seal(self.heap.share((Work::Eval(child, env.clone()), wall)));
        match (control::enter(tag), operands) {
            (C::Lookup, D::Slot(i)) => env.get(i),
            (C::Literal, D::Word(w)) => Work::Value(Item::word(w.clone())),
            (C::Capture, D::One(a)) => Work::Value(Item(Data::Closure(a, env))),
            (C::EvalApply, D::Two(a, b)) => frame(a, Plain::Apply(b, env.clone())),
            (C::EvalLet, D::Two(a, b)) => frame(a, Plain::LetE(b, env.clone())),
            (C::EvalBranch, D::Three(c, a, b)) => frame(c, Plain::Branch(a, b, env.clone())),
            (C::EvalLeft, D::Two(a, b)) => frame(a, Plain::Left(b, env.clone())),
            (C::EvalFst, D::One(a)) => frame(a, Plain::Fst),
            (C::EvalSnd, D::One(a)) => frame(a, Plain::Snd),
            (C::Empty, D::Empty) => Work::Value(Item(Data::EmptyRecord)),
            (C::EvalFirst, D::Field(i, x, r)) => frame(x, Plain::First(i, r, env.clone())),
            (C::EvalField, D::Label(i, a)) => frame(a, Plain::Field(i)),
            (C::EvalVariant, D::Label(i, a)) => frame(a, Plain::Variant(i)),
            (C::EvalEmit, D::Request(k, a)) => frame(a, Plain::Emit(k)),
            (C::EvalBoundary, D::Barrier(b, a)) => seal(a, Wall::Boundary(b)),
            (C::EvalHandler, D::Handler(k, x, r, a)) => seal(x, Wall::Handle(k, r, a, env.clone())),
            _ => Work::Stuck,
        }
    }
}
