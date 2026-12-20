//! Recognize a checked list traversal whose only updates are s = s + x
//! and i = i + 1. Keep the original test and the entire loop body so
//! interior entries, short columns and failed guards use normal dispatch.
use super::{I, Program, Slot, Step, Value, choices::Choices, handlers::Op as Control, lists};
use crate::recursive::branch::{Arithmetic, Base, Image, Op, Union};
use num_traits::{One, Zero};

#[derive(Clone)]
pub(crate) struct Sum {
    pub(crate) test: usize,
    column: usize,
    index: usize,
    last: usize,
    state: usize,
}

impl Program {
    // Called only after check_steps. Never infer purity from a source
    // name, a callback's type, or the presence of a particular library.
    pub(crate) fn prepare_sums(&self, steps: &mut [Step], private: impl Fn(usize) -> bool) {
        if self.relocation.is_some() {
            return;
        }
        for pc in 3..steps.len() {
            if matches!(&steps[pc], Step::List(i) if matches!(i.op, lists::Op::Walk(..)))
                && let Some(plan) = Sum::recognize(&self.executable.0, steps, pc - 3, &private)
            {
                steps[pc - 3] = Step::Sum(Box::new(plan));
            }
        }
    }
}

impl Sum {
    fn recognize(
        image: &Image,
        steps: &[Step],
        head: usize,
        private: &impl Fn(usize) -> bool,
    ) -> Option<Self> {
        let body = |i: usize| image.bodies.get(image.public() + i);
        let code = |i| Some(body(i)?.code.as_slice());
        let typed = |i, base| {
            body(i)
                .and_then(|b| b.entries[Base::Bool as usize].as_ref())
                .is_some_and(|e| e.nominal.is_none() && e.returns == Union::atom(base))
        };
        let [
            Step::Eval(test),
            Step::Unless { test: flag, target },
            Step::Jump(exit),
            Step::List(walk),
            rest @ ..,
        ] = steps.get(head..)?
        else {
            return None;
        };
        let lists::Op::Walk(column, index) = walk.op else {
            return None;
        };
        let [
            I::Capture(i),
            I::Capture(last),
            I::Op(Op::Greater),
            I::Return,
        ] = code(*test)?
        else {
            return None;
        };
        if walk.cast.is_some()
            || *i != index
            || test != flag
            || *target != head + 3
            || !private(*test)
            || !typed(index, Base::Int)
            || !typed(*last, Base::Int)
        {
            return None;
        }

        // A unit handler around a pure body has no parameter writes.
        // Match its normal return below, after checking the entire body.
        let (handler, rest) = match rest {
            [Step::Handler(op), body @ ..] => {
                let Control::Enter(h) = op.as_ref() else {
                    return None;
                };
                if !h.initial.is_empty() || h.value.is_some() || h.out.is_some() {
                    return None;
                }
                (Some((steps.len() - rest.len(), h.after)), body)
            }
            _ => (None, rest),
        };

        // A reference read in a for loop saves the old sum before
        // addition. A fold callback uses its accumulator directly.
        let (copy, rest) = match rest {
            [Step::Eval(tmp), Step::Eval(_), ..] => (Some(*tmp), &rest[1..]),
            _ => (None, rest),
        };
        let [Step::Eval(sum), Step::Set { to: state, from }, rest @ ..] = rest else {
            return None;
        };
        let [I::Capture(a), I::Capture(b), I::Op(op), I::Return] = code(*sum)? else {
            return None;
        };
        let base = match op {
            Op::Add => Base::Int,
            Op::Real(Arithmetic::Add) => Base::Float,
            _ => return None,
        };
        if let Some(tmp) = copy
            && !(walk.to < tmp
                && tmp < *sum
                && private(tmp)
                && matches!(code(tmp)?, [I::Capture(src), I::Return] if src == state))
        {
            return None;
        }
        // Enter → pure addition → Yield → Finish returns directly
        // to after. No Perform can reach any of the operation clauses.
        let rest = if let Some((owner, after)) = handler {
            let [Step::Handler(y), Step::Handler(f), tail @ ..] = rest else {
                return None;
            };
            if !matches!(y.as_ref(), Control::Yield(id) if *id == owner)
                || !matches!(f.as_ref(), Control::Finish { owner: id, result: None } if *id == owner)
                || after < steps.len() - tail.len()
            {
                return None;
            }
            steps.get(after..)?
        } else {
            rest
        };
        let [
            Step::Eval(next),
            Step::Set {
                to: counter,
                from: increment,
            },
            Step::Jump(back),
            suffix @ ..,
        ] = rest
        else {
            return None;
        };
        let [
            I::Capture(source),
            I::Push(Value::Num(one)),
            I::Op(Op::Add),
            I::Return,
        ] = code(*next)?
        else {
            return None;
        };
        if *exit != steps.len() - suffix.len()
            || *back != head
            || *source != index
            || *counter != index
            || next != increment
            || !one.is_one()
            || !typed(*next, Base::Int)
            || !private(*next)
        {
            return None;
        }
        if *a != copy.unwrap_or(*state)
            || *b != walk.to
            || from != sum
            || !private(*sum)
            || ![column, walk.to, *state, *sum]
                .into_iter()
                .all(|slot| typed(slot, base))
        {
            return None;
        }
        // No destination may alias the bound or any earlier input.
        if !(column < index
            && *state < index
            && *last < index
            && state != last
            && index < *test
            && *test < walk.to
            && walk.to < *sum
            && sum < next)
        {
            return None;
        }
        Some(Self {
            test: *test,
            column,
            index,
            last: *last,
            state: *state,
        })
    }

    pub(super) fn advance(&self, cells: &mut [Slot], choices: &mut Choices) -> Option<()> {
        // The ordinary last iteration overwrites every private scratch
        // cell before reading it and takes the original loop exit.
        if let Value::Num(i) = &cells.get(self.index)?.atom()?.value
            && i.is_zero()
            && let Value::Num(last) = &cells.get(self.last)?.atom()?.value
            && let Ok(end) = usize::try_from(last)
            && let Slot::List(xs) = cells.get(self.column)?
            && let Some(seed) = cells.get(self.state)?.atom()
            && let Some(sum) = xs.sum_prefix(end, &seed.value)
        {
            *choices.destination(cells, self.state)? = Slot::scalar(sum);
            *choices.destination(cells, self.index)? = Slot::scalar(Value::Num(end.into()));
        }
        Some(())
    }
}
