//! Only a finite, zero-based range that yields its own index after a
//! single checked test. Non-total key reads re-enter the handler.
use super::*;

#[derive(Clone)]
pub(crate) struct Rows {
    limit: Limit,
    column: usize,
    guard: filtered::Guard,
}

#[derive(Clone)]
enum Limit {
    Fixed(usize),
    Cell(usize),
}

impl Rows {
    pub(super) fn run(&self, cells: &[Slot]) -> Option<lists::List> {
        let n = match self.limit {
            Limit::Fixed(n) => n,
            Limit::Cell(i) => {
                let Value::Num(n) = &cells.get(i)?.atom()?.value else {
                    return None;
                };
                usize::try_from(n).ok()?
            }
        };
        let Slot::List(column) = cells.get(self.column)? else {
            return None;
        };
        self.guard.select(column, n, cells)
    }
}

impl Check<'_> {
    pub(super) fn selected_rows(
        &self,
        steps: &[Step],
        owner: usize,
        h: &Code,
    ) -> Option<(Rows, usize)> {
        let [branch, reject] = h.clauses.as_slice() else {
            return None;
        };
        let [
            Step::Eval(i),
            Step::Eval(done),
            Step::Unless { test, target },
            Step::Jump(exhausted),
            choose,
            Step::Unless {
                test: answer,
                target: skip,
            },
            Step::Eval(x),
            Step::Jump(cont),
            Step::Jump(no),
            Step::Eval(next),
            Step::Set { to, from },
            Step::Jump(back),
            empty,
            Step::List(read),
            Step::Eval(keep),
            Step::Unless {
                test: cond,
                target: drop,
            },
            Step::Jump(accept),
            deny,
            Step::Handler(yield_op),
            Step::List(one),
            value_end,
        ] = steps.get(owner + 1..branch.entry)?
        else {
            return None;
        };
        let L::Read(column, k) = read.op else {
            return None;
        };
        let slots = [*i, *done, *answer, *x, *next, read.to, *keep, one.to];
        if *i != h.first
            || column >= h.first
            || !slots.windows(2).all(|w| w[0] < w[1])
            || ![i, done, x, next, keep]
                .iter()
                .all(|id| (self.private)(**id))
            || test != done
            || *target != owner + 5
            || *exhausted != owner + 13
            || *skip != owner + 10
            || no != skip
            || *cont != owner + 14
            || *back != owner + 2
            || to != i
            || from != next
            || k != *x
            || cond != keep
            || *drop != owner + 18
            || *accept != owner + 19
            || read.cast.is_some()
            || one.cast.is_some()
            || h.value != Some(*x)
            || singleton(&one.op)? != *x
            || one.to != h.body_end
            || !matches!(yield_op.as_ref(),Control::Yield(id) if *id==owner)
            || !finish(value_end, owner, one.to)
            || !send(choose, branch.operation, Some(*answer))
            || !send(empty, reject.operation, None)
            || !send(deny, reject.operation, None)
            || !matches!(self.code(*i)?,[I::Push(Value::Num(n)),I::Return] if n.is_zero())
            || !matches!(self.code(*next)?,[I::Capture(a),I::Push(Value::Num(n)),I::Op(Op::Add),I::Return] if a==i && n.is_one())
            || !matches!(self.code(*x)?,[I::Capture(a),I::Return] if a==i)
        {
            return None;
        }
        let [
            I::Capture(idx),
            size,
            I::Push(Value::Num(one_less)),
            I::Op(Op::Sub),
            I::Op(Op::Greater),
            I::Return,
        ] = self.code(*done)?
        else {
            return None;
        };
        if idx != i || !one_less.is_one() {
            return None;
        }
        let limit = match size {
            I::Push(Value::Num(n)) => Limit::Fixed(usize::try_from(n).ok()?),
            I::Capture(n) if *n < *i && self.typed(*n, Base::Int) => Limit::Cell(*n),
            _ => return None,
        };
        let guard = self.guard(*keep, &[(read.to, column)], *i)?;
        Some((
            Rows {
                limit,
                column,
                guard,
            },
            one.to,
        ))
    }
}
