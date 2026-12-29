//! Optional reductions at checked loop heads. Keep the original test
//! and every interior instruction for fallback, exits and resumptions.
use super::{I, Program, Slot, Step, Value, choices::Choices, handlers::Op as Control, lists};
use crate::recursive::branch::{Arithmetic, Base, Image, Op, Union};
use num_traits::{One, Zero};

mod collect;
pub(super) use collect::Collect;
mod fill;
mod filtered;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
mod native;
mod project;
mod rotation;
mod row;
mod scale;
mod scatter;
use filtered::Filtered;

#[derive(Clone)]
pub(crate) struct Sum {
    pub(crate) test: usize,
    index: usize,
    bound: Bound,
    reduction: Reduction,
}

#[derive(Clone, Copy)]
enum Bound {
    Last(usize),
    Length(usize),
    Fixed(usize),
}

#[derive(Clone)]
enum Reduction {
    Column { column: usize, state: usize },
    Filtered(Filtered),
    Indexed { indices: usize, plan: Filtered },
    Fill(fill::Plan),
    Map(project::Map),
    Rotation(rotation::Plan),
    Scatter(scatter::Plan),
}

impl Program {
    // Called only after check_steps. Never infer purity from a source
    // name, a callback's type, or the presence of a particular library.
    pub(crate) fn prepare_sums(&self, steps: &mut [Step], private: impl Fn(usize) -> bool) {
        if self.relocation.is_some() {
            return;
        }
        let check = Check {
            image: &self.executable.0,
            private: &private,
        };
        for pc in 0..steps.len() {
            if let Step::Handler(op) = &steps[pc]
                && let Control::Enter(h) = op.as_ref()
                && let Some(plan) = check.collector(steps, pc, h)
                && let Step::Handler(op) = &mut steps[pc]
                && let Control::Enter(h) = op.as_mut()
            {
                h.collect = Some(Box::new(plan));
            }
            if pc >= 3
                && matches!(steps[pc - 2], Step::Unless { .. })
                && matches!(steps[pc - 1], Step::Jump(_))
                && let Some(plan) = check.recognize(steps, pc - 3)
            {
                steps[pc - 3] = Step::Sum(Box::new(plan));
            }
        }
    }
}

impl Sum {
    pub(super) fn advance(&self, cells: &mut [Slot], choices: &mut Choices) -> Option<()> {
        let Value::Num(i) = &cells.get(self.index)?.atom()?.value else {
            return None;
        };
        // An open fold may have already run its first callback to
        // specialize the output layout. The plan also checks its state.
        let staged = !i.is_zero();
        if staged
            && !(matches!(self.reduction, Reduction::Fill(_) | Reduction::Map(_)) && i.is_one())
        {
            return Some(());
        }
        let Some(mut end) = self.bound.last(cells) else {
            return Some(());
        };
        // A selected fold, map or rotation leaves the counter at the exit
        // test. Ordinary reductions still replay the final row.
        if end == 0 && !matches!(self.reduction, Reduction::Indexed { .. }) {
            return Some(());
        }
        match &self.reduction {
            Reduction::Column { column, state } => {
                let Slot::List(xs) = cells.get(*column)? else {
                    return Some(());
                };
                let Some(sum) = xs.sum_prefix(end, &cells.get(*state)?.atom()?.value) else {
                    return Some(());
                };
                *choices.destination(cells, *state)? = Slot::scalar(sum);
            }
            Reduction::Scatter(plan) => {
                let Some(outputs) = plan.run(cells, end) else {
                    return Some(());
                };
                for (slot, value) in outputs {
                    *choices.destination(cells, slot)? = Slot::List(value);
                }
            }
            Reduction::Rotation(plan) => {
                let Some(count) = end.checked_add(1) else {
                    return Some(());
                };
                let Some([top, bottom]) = plan.run(cells, count) else {
                    return Some(());
                };
                for (slot, value) in plan.outputs.into_iter().zip([top, bottom]) {
                    *choices.destination(cells, slot)? = Slot::List(value);
                }
                end = count;
            }
            Reduction::Fill(plan) => {
                let Some(count) = end.checked_add(1) else {
                    return Some(());
                };
                if !plan.run(cells, choices, count, staged)? {
                    return Some(());
                }
                end = count;
            }
            Reduction::Map(plan) => {
                if !plan.run(cells, choices, end, staged)? {
                    return Some(());
                }
                end += 1;
            }
            Reduction::Filtered(plan) | Reduction::Indexed { plan, .. } => {
                let selected = if let Reduction::Indexed { indices, .. } = &self.reduction {
                    let Slot::List(xs) = cells.get(*indices)? else {
                        return Some(());
                    };
                    let Some(rows) = xs
                        .selected()
                        .filter(|_| xs.len().checked_sub(1) == Some(end))
                    else {
                        return Some(());
                    };
                    end += 1;
                    Some(rows)
                } else {
                    None
                };
                let Some(totals) = plan.reduce(cells, end, selected) else {
                    return Some(());
                };
                for (state, value) in totals {
                    *choices.destination(cells, state)? = Slot::scalar(value);
                }
            }
        }
        *choices.destination(cells, self.index)? = Slot::scalar(Value::Num(end.into()));
        Some(())
    }
}

impl Bound {
    fn last(self, cells: &[Slot]) -> Option<usize> {
        let read = |slot: usize| {
            let Value::Num(n) = &cells.get(slot)?.atom()?.value else {
                return None;
            };
            usize::try_from(n).ok()
        };
        match self {
            Self::Last(i) => read(i),
            Self::Length(i) => read(i)?.checked_sub(1),
            Self::Fixed(n) => Some(n),
        }
    }

    fn depends_on(self, slot: usize) -> bool {
        matches!(self, Self::Last(i) | Self::Length(i) if i == slot)
    }
}

struct Check<'a> {
    image: &'a Image,
    private: &'a dyn Fn(usize) -> bool,
}

impl Check<'_> {
    fn code(&self, slot: usize) -> Option<&[I]> {
        Some(&self.image.bodies.get(self.image.public() + slot)?.code)
    }

    fn typed(&self, slot: usize, base: Base) -> bool {
        self.image
            .bodies
            .get(self.image.public() + slot)
            .and_then(|b| b.entries[Base::Bool as usize].as_ref())
            .is_some_and(|e| e.nominal.is_none() && e.returns == Union::atom(base))
    }

    fn recognize(&self, steps: &[Step], head: usize) -> Option<Sum> {
        let [
            Step::Eval(test),
            Step::Unless { test: flag, target },
            Step::Jump(exit),
            ..,
        ] = steps.get(head..)?
        else {
            return None;
        };
        if test != flag || *target != head + 3 || !(self.private)(*test) {
            return None;
        }
        let [I::Capture(index), limit @ .., I::Op(Op::Greater), I::Return] = self.code(*test)?
        else {
            return None;
        };
        let index = *index;
        if index >= *test || !self.typed(index, Base::Int) {
            return None;
        }
        let stable = |i| i < index && self.typed(i, Base::Int);
        let bound = match limit {
            [I::Capture(i)] if stable(*i) => Bound::Last(*i),
            [I::Capture(i), I::Push(Value::Num(one)), I::Op(Op::Sub)]
                if one.is_one() && stable(*i) =>
            {
                Bound::Length(*i)
            }
            [
                I::Push(Value::Num(n)),
                I::Push(Value::Num(one)),
                I::Op(Op::Sub),
            ] if one.is_one() => Bound::Fixed(usize::try_from(n).ok()?.checked_sub(1)?),
            [I::Push(Value::Num(n))] => Bound::Fixed(usize::try_from(n).ok()?),
            _ => return None,
        };
        let [
            body @ ..,
            Step::Eval(next),
            Step::Set { to, from },
            Step::Jump(back),
        ] = steps.get(*target..*exit)?
        else {
            return None;
        };
        if *back != head
            || *to != index
            || from != next
            || !(self.private)(*next)
            || !self.typed(*next, Base::Int)
            || !matches!(self.code(*next)?, [I::Capture(i), I::Push(Value::Num(n)), I::Op(Op::Add), I::Return]
                if *i == index && n.is_one())
        {
            return None;
        }

        // Inspect the intact body. A constant range map has no input
        // column to read and must not skip even a loop handler.
        if matches!(body.first(), Some(Step::Eval(_))) {
            return Some(Sum {
                test: *test,
                index,
                bound,
                reduction: Reduction::Fill(self.fill(body, index, bound, *test, *next)?),
            });
        }

        // List iteration loads the row before a possible loop handler.
        // A range loop with indexed reads loads it inside that handler.
        let mut row = smallvec::SmallVec::<[(usize, usize); 3]>::new();
        let mut scratch = *test;
        let (walks, rest) = split_reads(body);
        let mut body = rest;
        let mut start = *target + walks.len();
        let mut handler_value = None;
        if let [Step::Handler(op), inner @ ..] = rest {
            let Control::Enter(h) = op.as_ref() else {
                return None;
            };
            let owner = start;
            start += 1;
            if !h.initial.is_empty() || h.out.is_some() || h.after != exit - 3 {
                return None;
            }
            // Loop control leaves two unreachable operation clauses
            // after the ordinary return. Never search nested bodies.
            let [run @ .., Step::Handler(y), Step::Handler(f), _, _] = inner else {
                return None;
            };
            if !matches!(y.as_ref(), Control::Yield(id) if *id == owner)
                || !matches!(f.as_ref(), Control::Finish {owner: id, result: None} if *id == owner)
            {
                return None;
            }
            handler_value = h.value;
            body = run;
        }
        let (reads, rest) = split_reads(body);
        start += reads.len();
        for step in walks.iter().chain(reads) {
            let Step::List(inst) = step else { return None };
            let (lists::Op::Walk(column, key) | lists::Op::Read(column, key)) = inst.op else {
                return None;
            };
            if inst.cast.is_some() || key != index || column >= index || inst.to <= scratch {
                return None;
            }
            scratch = inst.to;
            row.push((inst.to, column));
        }
        if scratch >= *next || row.is_empty() {
            return None;
        }
        let reduction = if let [(item, column)] = row.as_slice()
            && handler_value.is_none()
            && let Some(state) = self.single(rest, *item, *column, *next)
        {
            if state >= index || bound.depends_on(state) {
                return None;
            }
            Reduction::Column {
                column: *column,
                state,
            }
        } else if handler_value.is_none()
            && let Some(plan) = self.rotation(rest, &row, index, bound, *next)
        {
            Reduction::Rotation(plan)
        } else if handler_value.is_none()
            && let Some(plan) = self.map(start, rest, &row, index, bound, *next)
        {
            Reduction::Map(plan)
        } else if let [(item, indices)] = row.as_slice()
            && handler_value.is_none()
            && let Some(plan) = self.indexed(rest, *item, *indices, index, bound, *next)
        {
            Reduction::Indexed {
                indices: *indices,
                plan,
            }
        } else if let [(key, indices)] = row.as_slice()
            && handler_value.is_none()
            && let Some(plan) = self.scatter(rest, *key, *indices, index, bound, *next)
        {
            Reduction::Scatter(plan)
        } else {
            Reduction::Filtered(self.filtered(
                start,
                rest,
                &row,
                index,
                bound,
                *next,
                handler_value,
            )?)
        };
        Some(Sum {
            test: *test,
            index,
            bound,
            reduction,
        })
    }

    fn single(&self, steps: &[Step], item: usize, column: usize, next: usize) -> Option<usize> {
        let (copy, sum, state, from) = match steps {
            [Step::Eval(tmp), Step::Eval(s), Step::Set { to, from }] => {
                (Some(*tmp), *s, *to, *from)
            }
            [Step::Eval(s), Step::Set { to, from }] => (None, *s, *to, *from),
            _ => return None,
        };
        let [I::Capture(a), I::Capture(b), I::Op(op), I::Return] = self.code(sum)? else {
            return None;
        };
        let base = addition(*op)?;
        if let Some(tmp) = copy
            && !(item < tmp
                && tmp < sum
                && (self.private)(tmp)
                && matches!(self.code(tmp)?, [I::Capture(src), I::Return] if *src == state))
        {
            return None;
        }
        (*a == copy.unwrap_or(state)
            && *b == item
            && sum == from
            && item < sum
            && sum < next
            && state != column
            && (self.private)(sum)
            && [column, item, state, sum]
                .into_iter()
                .all(|slot| self.typed(slot, base)))
        .then_some(state)
    }
}

fn split_reads(steps: &[Step]) -> (&[Step], &[Step]) {
    let n = steps
        .iter()
        .take_while(|s| matches!(s, Step::List(i) if matches!(i.op, lists::Op::Read(..) | lists::Op::Walk(..))))
        .count();
    steps.split_at(n)
}

fn addition(op: Op) -> Option<Base> {
    match op {
        Op::Add => Some(Base::Int),
        Op::Real(Arithmetic::Add) => Some(Base::Float),
        _ => None,
    }
}
