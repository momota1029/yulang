//! Match the complete diamond of a filtered reduction. All sources
//! precede the counter. All temporary destinations increase strictly.
//! The only writes crossing iterations are independent self-additions.
use super::super::handlers::Closing;
use super::*;
use lists::sum::{Column, Total};
use smallvec::SmallVec;

mod run;

#[derive(Clone)]
pub(super) struct Filtered {
    columns: Box<[usize]>,
    key: usize,
    comparison: Comparison,
    cutoff: Cutoff,
    updates: Box<[Update]>,
}

#[derive(Clone, Copy)]
enum Comparison {
    Less,
    Greater,
    Equal,
}

#[derive(Clone, Copy)]
enum Cutoff {
    Int(i64),
    Float(f64),
    Cell(usize, Base),
}

#[derive(Clone, Copy)]
struct Update {
    state: usize,
    source: Source,
}

#[derive(Clone, Copy)]
enum Source {
    One,
    Int(usize),
    Float(usize),
}

impl Check<'_> {
    pub(super) fn filtered(
        &self,
        start: usize,
        steps: &[Step],
        row: &[(usize, usize)],
        index: usize,
        bound: Bound,
        next: usize,
        handler_value: Option<usize>,
    ) -> Option<Filtered> {
        let [Step::Eval(test), Step::Unless { test: flag, target }, ..] = steps else {
            return None;
        };
        if test != flag || *test <= row.last()?.0 || !(self.private)(*test) {
            return None;
        }
        let [I::Capture(x), rhs, I::Op(op), I::Return] = self.code(*test)? else {
            return None;
        };
        let (base, comparison) = match op {
            Op::Greater => (Base::Int, Comparison::Greater),
            Op::Less => (Base::Int, Comparison::Less),
            Op::Eq => (Base::Int, Comparison::Equal),
            Op::Real(Arithmetic::Greater) => (Base::Float, Comparison::Greater),
            Op::Real(Arithmetic::Less) => (Base::Float, Comparison::Less),
            Op::Real(Arithmetic::Eq) => (Base::Float, Comparison::Equal),
            _ => return None,
        };
        let column = |slot, base| {
            let i = row.binary_search_by_key(&slot, |&(to, _)| to).ok()?;
            (self.typed(slot, base) && self.typed(row[i].1, base)).then_some(i)
        };
        let key = column(*x, base)?;
        let cutoff = match rhs {
            I::Push(Value::Num(n)) if base == Base::Int => Cutoff::Int(i64::try_from(n).ok()?),
            I::Push(Value::Float(n)) if base == Base::Float => Cutoff::Float(f64::from_bits(*n)),
            I::Capture(i) if *i < index && self.typed(*i, base) => Cutoff::Cell(*i, base),
            _ => return None,
        };

        // Both edges must converge immediately. The else arm cannot
        // contain even a single extra evaluation.
        let join = target.checked_sub(start)?;
        let [mutations @ .., Step::Jump(end)] = steps.get(2..join)? else {
            return None;
        };
        if end != target || mutations.is_empty() {
            return None;
        }
        let merge = steps.get(join..)?;
        let references = matches!(mutations.last(), Some(Step::Set { .. }));
        let mut updates = Vec::new();
        let mut results = Vec::new();
        let mut scratch = Scratch {
            check: self,
            last: *test,
            next,
        };
        let mut actions = mutations.iter();
        while let Some(step) = actions.next() {
            let (state, sum) = if references {
                let tmp = scratch.eval(step)?;
                let [I::Capture(state), I::Return] = self.code(tmp)? else {
                    return None;
                };
                let sum = scratch.eval(actions.next()?)?;
                if !matches!(actions.next()?, Step::Set {to, from} if to == state && *from == sum)
                    || !matches!(self.code(sum)?.first(), Some(I::Capture(i)) if *i == tmp)
                {
                    return None;
                }
                (*state, sum)
            } else {
                let sum = scratch.eval(step)?;
                let I::Capture(state) = self.code(sum)?.first()? else {
                    return None;
                };
                (*state, sum)
            };
            let [I::Capture(_), arg, I::Op(op), I::Return] = self.code(sum)? else {
                return None;
            };
            let base = addition(*op)?;
            let source = match arg {
                I::Push(Value::Num(n)) if base == Base::Int && n.is_one() => Source::One,
                I::Capture(slot) if base == Base::Int => Source::Int(column(*slot, base)?),
                I::Capture(slot) if base == Base::Float => Source::Float(column(*slot, base)?),
                _ => return None,
            };
            if state >= index
                || bound.depends_on(state)
                || matches!(cutoff, Cutoff::Cell(i, _) if state == i)
                || !self.typed(state, base)
                || !self.typed(sum, base)
            {
                return None;
            }
            results.push(sum);
            updates.push(Update { state, source });
        }
        // Sorting the destinations also catches duplicate reference
        // writes without imposing declaration order on unrelated sums.
        let mut states: SmallVec<[usize; 4]> = updates.iter().map(|u| u.state).collect();
        states.sort_unstable();
        if states.windows(2).any(|w| w[0] == w[1])
            || row.iter().any(|&(_, xs)| states.binary_search(&xs).is_ok())
        {
            return None;
        }
        if references {
            let value = scratch.unit(merge, *test, *target)?;
            if handler_value.is_some_and(|i| i != value) {
                return None;
            }
        } else {
            if handler_value.is_some() {
                return None;
            }
            scratch.merge(merge, *test, &updates, &mut results)?;
        }
        Some(Filtered {
            columns: row.iter().map(|&(_, xs)| xs).collect(),
            key,
            comparison,
            cutoff,
            updates: updates.into_boxed_slice(),
        })
    }
}

struct Scratch<'a> {
    check: &'a Check<'a>,
    last: usize,
    next: usize,
}

impl Scratch<'_> {
    fn fresh(&mut self, to: usize) -> Option<usize> {
        if self.last < to && to < self.next {
            self.last = to;
            Some(to)
        } else {
            None
        }
    }

    fn eval(&mut self, step: &Step) -> Option<usize> {
        let Step::Eval(to) = step else { return None };
        if !(self.check.private)(*to) {
            return None;
        }
        self.fresh(*to)
    }

    // The two branch-local closures and their join have already
    // been checked as opaque slots, distinct from scalar Eval outputs.
    // Only the last row can supply a value outside the loop.
    fn unit(&mut self, steps: &[Step], flag: usize, pc: usize) -> Option<usize> {
        let [
            Step::Unless { test, target },
            Step::Handler(a),
            Step::Set { to, from: yes },
            Step::Jump(end),
            Step::Handler(b),
            Step::Set { to: out, from: no },
        ] = steps
        else {
            return None;
        };
        if *test != flag || *target != pc + 4 || *end != pc + 6 || to != out {
            return None;
        }
        for (op, src) in [(a, yes), (b, no)] {
            let Control::Closing(Closing::Pack { layout, to }) = op.as_ref() else {
                return None;
            };
            if !layout.is_empty() || to != src {
                return None;
            }
            self.fresh(*src)?;
        }
        self.fresh(*to)
    }

    // A fold selects the old value on rejection and commits all tuple
    // components only after the final selection and its optional copies.
    fn merge(
        &mut self,
        steps: &[Step],
        flag: usize,
        updates: &[Update],
        results: &mut [usize],
    ) -> Option<()> {
        let mut steps = steps.iter();
        for (u, result) in updates.iter().zip(results.iter_mut()) {
            let slot = self.eval(steps.next()?)?;
            let [
                I::Capture(test),
                I::JumpUnless(4),
                I::Capture(yes),
                I::Jump(5),
                I::Capture(no),
                I::Return,
            ] = self.check.code(slot)?
            else {
                return None;
            };
            if *test != flag || yes != result || *no != u.state {
                return None;
            }
            *result = slot;
        }
        if results.len() > 1 {
            for result in results.iter_mut() {
                let tmp = self.eval(steps.next()?)?;
                if !matches!(self.check.code(tmp)?, [I::Capture(i), I::Return] if i == result) {
                    return None;
                }
                *result = tmp;
            }
        }
        for (u, result) in updates.iter().zip(results) {
            if !matches!(steps.next()?, Step::Set { to, from } if *to == u.state && from == result)
            {
                return None;
            }
        }
        steps.next().is_none().then_some(())
    }
}
