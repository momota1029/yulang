//! Application, completion of a frame, and interaction with the caller.
use super::{
    Runtime, Value, Word,
    control::{self, Command as C},
    data::*,
};
use crate::effect::stack::Stack;
use num_bigint::Sign;
use num_traits::ToPrimitive;

impl<'p> Runtime<'p> {
    /// Reuse a pulse for any number of independent exchanges. An impossible
    /// exchange is rejected. Applying a non-function instead starts a job
    /// whose first observation will be Error.
    pub fn feed(&self, h: &Pulse<'p>, f: Feed<'p>) -> Option<State<'p>> {
        self.exchange(h, f).0
    }

    /// The second result records whether a global instruction was requested.
    pub fn exchange(&self, h: &Pulse<'p>, f: Feed<'p>) -> (Option<State<'p>>, bool) {
        let cmd = control::feed(h.tag(), f.tag());
        let (x, arg) = match (cmd, h, f) {
            (C::Answer, Pulse::Request(r), Feed::Answer(v)) => {
                let mut stack = Stack::default();
                stack.restore(&r.saved);
                return (
                    Some(State {
                        focus: Work::Value(v),
                        stack,
                    }),
                    false,
                );
            }
            (C::ApplyResult, Pulse::Done(v), Feed::CallResult(x)) => (v.clone(), x),
            (C::ApplyPayload, Pulse::Request(r), Feed::CallPayload(x)) => (r.payload.clone(), x),
            (C::ApplyResume, Pulse::Request(r), Feed::CallResume(x)) => {
                (Item(Data::Resume(r.saved.clone())), x)
            }
            _ => return (None, false),
        };
        let mut stack = Stack::default();
        let (focus, read) = self.apply(control::call(x.0.tag()), x, arg.0, &mut stack);
        (Some(State { focus, stack }), read)
    }

    fn apply(
        &self,
        cmd: C,
        f: Item<'p>,
        x: Work<'p>,
        stack: &mut Stack<Frame<'p>>,
    ) -> (Work<'p>, bool) {
        let focus = match (cmd, f.0) {
            (C::CallClosure, Data::Closure(body, env)) => Work::Eval(body, env.cons(&self.heap, x)),
            (C::CallResume, Data::Resume(k)) => {
                stack.push(Frame::Plain(Plain::Resume(k)));
                x
            }
            (C::CallGlobal, Data::External(Word::Scalar(Value::Num(i))))
                if i.sign() != Sign::Minus =>
            {
                // An outsized positive index is an absent entry. Never truncate it.
                let body = i.to_usize().and_then(|i| self.library.get(i));
                let focus = body
                    .map(|p| Work::Code(Pc::entry(p), self.globals.cons(&self.heap, x)))
                    .unwrap_or(Work::Stuck);
                return (focus, true);
            }
            (C::CallAbort, Data::Abort) => {
                stack.push(Frame::Plain(Plain::Abort));
                x
            }
            _ => Work::Stuck,
        };
        (focus, false)
    }

    pub(super) fn finish(&self, v: Item<'p>, mut stack: Stack<Frame<'p>>) -> (Pulse<'p>, bool) {
        let Some(head) = stack.pop() else {
            return (Pulse::Done(v), false);
        };
        if let Frame::Plain(p) = head {
            let (focus, read) = self.accept(p, v, &mut stack);
            return (Pulse::Step(State { focus, stack }), read);
        }
        // The stack removes an exhausted plain window without emitting a
        // separate seam. The only remaining delimiters have real work to do.
        let focus = match (control::complete(head.wall()), head) {
            (C::ExitBoundary, Frame::Wall(Wall::Boundary(_))) => Work::Value(v),
            (C::HandleReturn, Frame::Wall(Wall::Handle(_, r, _, env))) => {
                Work::Eval(r, env.cons(&self.heap, Work::Value(v)))
            }
            _ => return (Pulse::Error, false),
        };
        (Pulse::Step(State { focus, stack }), false)
    }

    fn accept(&self, p: Plain<'p>, v: Item<'p>, stack: &mut Stack<Frame<'p>>) -> (Work<'p>, bool) {
        let op = control::accept(p.tag(), v.0.tag());
        let focus = match (op, p) {
            (C::BindGroup, Plain::Group(p, env)) => {
                Work::Code(p, env.cons(&self.heap, Work::Value(v)))
            }
            (action, Plain::Apply(x, env)) => {
                return self.apply(action, v, Work::Eval(x, env), stack);
            }
            (C::BindLet, Plain::LetE(x, env)) => {
                Work::Eval(x, env.cons(&self.heap, Work::Value(v)))
            }
            (C::Choose, Plain::Branch(yes, no, env)) => {
                let truth = matches!(v.0, Data::Leaf(Word::Scalar(Value::Bit(true))));
                Work::Eval(if truth { yes } else { no }, env)
            }
            (C::EvalRight, Plain::Left(y, env)) => {
                stack.push(Frame::Plain(Plain::Right(v)));
                Work::Eval(y, env)
            }
            (C::Pair, Plain::Right(x)) => Work::Value(Item(Data::Pair(self.heap.share((x, v))))),
            (C::Fst, Plain::Fst) | (C::Snd, Plain::Snd) => {
                let Data::Pair(pair) = v.0 else {
                    return (Work::Stuck, false);
                };
                Work::Value(if op == C::Fst {
                    pair.0.clone()
                } else {
                    pair.1.clone()
                })
            }
            (C::EvalRest, Plain::First(i, r, env)) => {
                stack.push(Frame::Plain(Plain::Rest(i, v)));
                Work::Eval(r, env)
            }
            (C::Record, Plain::Rest(i, x)) => {
                Work::Value(Item(Data::Record(i, self.heap.share((x, v)))))
            }
            (C::Field, Plain::Field(i)) => v.field(i).cloned().map_or(Work::Stuck, Work::Value),
            (C::Variant, Plain::Variant(i)) => {
                Work::Value(Item(Data::Variant(i, self.heap.share(v))))
            }
            (C::Request, Plain::Emit(k)) => Work::Ask(k, v),
            (C::Reply, Plain::Resume(k)) => {
                stack.restore(&k);
                Work::Value(v)
            }
            (C::Raise, Plain::Abort) => match v.0 {
                Data::Leaf(w) => Work::Abort(w),
                _ => Work::Stuck,
            },
            _ => Work::Stuck,
        };
        (focus, false)
    }
}
