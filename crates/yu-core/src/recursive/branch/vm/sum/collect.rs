//! Recognize a closed true-first search after all operations have
//! been resolved. Match both clauses and both wrapped resumptions.
//! OrderedLoops.answers_eq applies only to this finite search.
use super::{
    super::handlers::{Code, Send},
    project::{Filter, Projection, singleton},
    *,
};
use lists::Op as L;

mod rows;

#[derive(Clone)]
pub(crate) struct Collect(Plan);

#[derive(Clone)]
enum Plan {
    Values {
        input: usize,
        filter: Filter,
        body: Projection,
    },
    Rows(rows::Rows),
}

impl Collect {
    pub(in super::super) fn run(&self, cells: &[Slot]) -> Option<lists::List> {
        match &self.0 {
            Plan::Rows(rows) => rows.run(cells),
            Plan::Values {
                input,
                body,
                filter,
            } => {
                let Slot::List(xs) = cells.get(*input)? else {
                    return None;
                };
                body.collect(xs.column(0)?, None, Some(*filter))
            }
        }
    }
}

impl Check<'_> {
    pub(super) fn collector(&self, steps: &[Step], owner: usize, h: &Code) -> Option<Collect> {
        let [branch, reject] = h.clauses.as_slice() else {
            return None;
        };
        if !h.initial.is_empty()
            || branch.operation == reject.operation
            || branch.payload.is_some()
            || reject.payload.is_some()
            || reject.entry != branch.entry + 6
            || h.after != reject.entry + 2
        {
            return None;
        }
        let (plan, last) = if matches!(steps.get(owner + 1), Some(Step::Eval(_))) {
            let (rows, last) = self.selected_rows(steps, owner, h)?;
            (Plan::Rows(rows), last)
        } else {
            self.values(steps, owner, h)?
        };
        let [
            Step::Eval(yes),
            left,
            Step::Eval(no),
            right,
            Step::List(both),
            branch_end,
            Step::List(nil),
            reject_end,
        ] = steps.get(branch.entry..h.after)?
        else {
            return None;
        };
        let L::Append(a, b) = both.op else {
            return None;
        };
        if ![yes, no].iter().all(|id| (self.private)(**id))
            || !matches!(self.code(*yes)?, [I::Push(Value::Bit(true)), I::Return])
            || !matches!(self.code(*no)?, [I::Push(Value::Bit(false)), I::Return])
            || !resume(left, owner, *yes, a)
            || !resume(right, owner, *no, b)
            || both.cast.is_some()
            || nil.cast.is_some()
            || !matches!(&nil.op,L::Pack(xs) if xs.is_empty())
            || !finish(branch_end, owner, both.to)
            || !finish(reject_end, owner, nil.to)
        {
            return None;
        }
        let slots = [last, *yes, a, *no, b, both.to, nil.to, h.out?];
        slots
            .windows(2)
            .all(|w| w[0] < w[1])
            .then_some(Collect(plan))
    }

    fn values(&self, steps: &[Step], owner: usize, h: &Code) -> Option<(Plan, usize)> {
        let [branch, reject] = h.clauses.as_slice() else {
            return None;
        };
        let [
            Step::List(len),
            Step::Eval(last),
            Step::Eval(i),
            Step::Eval(done),
            Step::Unless { test, target },
            Step::Jump(exhausted),
            Step::List(walk),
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
            Step::Eval(keep),
            Step::Unless {
                test: cond,
                target: drop,
            },
            Step::Jump(accept),
            deny,
            expr @ ..,
            Step::Handler(yield_op),
            Step::List(one),
            value_end,
        ] = steps.get(owner + 1..branch.entry)?
        else {
            return None;
        };
        let L::Length(input) = len.op else {
            return None;
        };
        if input >= h.first
            || len.to != h.first
            || len.cast.is_some()
            || walk.cast.is_some()
            || !matches!(walk.op,L::Walk(xs,k) if xs==input && k==*i)
            || *test != *done
            || *target != owner + 7
            || *exhausted != owner + 16
            || *skip != owner + 13
            || no != skip
            || *cont != owner + 17
            || *back != owner + 4
            || to != i
            || from != next
            || keep != cond
            || *drop != owner + 20
            || *accept != owner + 21
            || ![last, i, done, x, next, keep]
                .iter()
                .all(|id| (self.private)(**id))
        {
            return None;
        }
        if !matches!(self.code(*last)?,[I::Capture(l),I::Push(Value::Num(n)),I::Op(Op::Sub),I::Return] if *l==len.to && n.is_one())
            || !matches!(self.code(*i)?,[I::Push(Value::Num(n)),I::Return] if n.is_zero())
            || !matches!(self.code(*done)?,[I::Capture(a),I::Capture(b),I::Op(Op::Greater),I::Return] if a==i && b==last)
            || !matches!(self.code(*x)?,[I::Capture(item),I::Return] if *item==walk.to)
            || !matches!(self.code(*next)?,[I::Capture(a),I::Push(Value::Num(n)),I::Op(Op::Add),I::Return] if a==i && n.is_one())
            || !send(choose, branch.operation, Some(*answer))
            || !send(empty, reject.operation, None)
            || !send(deny, reject.operation, None)
        {
            return None;
        }
        let [
            I::Capture(key),
            I::Push(Value::Num(k)),
            I::Op(op),
            I::Return,
        ] = self.code(*keep)?
        else {
            return None;
        };
        let k = i64::try_from(k).ok()?;
        let filter = match op {
            Op::Greater => Filter::Greater(k),
            Op::Less => Filter::Less(k),
            Op::Eq => Filter::Equal(k),
            _ => return None,
        };
        let result = h.value?;
        if key != x
            || !self.typed(input, Base::Int)
            || !self.typed(walk.to, Base::Int)
            || one.cast.is_some()
            || singleton(&one.op)? != result
            || one.to != h.body_end
            || !matches!(yield_op.as_ref(),Control::Yield(id) if *id==owner)
            || !finish(value_end, owner, one.to)
        {
            return None;
        }
        let body = self.projection(expr, *x, input, result, *keep, one.to)?;

        let slots = [
            len.to, *last, *i, *done, walk.to, *answer, *x, *next, *keep, one.to,
        ];
        if !slots.windows(2).all(|w| w[0] < w[1]) {
            return None;
        }
        Some((
            Plan::Values {
                input,
                filter,
                body,
            },
            one.to,
        ))
    }
}

fn send(step: &Step, operation: usize, reply: Option<usize>) -> bool {
    let Step::Handler(op) = step else {
        return false;
    };
    matches!(op.as_ref(),Control::Perform(Send {operation:id,host:None,payload:None,reply:r,
        hidden,protected,installations,..}) if *id==operation && *r==reply && hidden.is_empty()
        && protected.is_empty() && installations.is_empty())
}

fn resume(step: &Step, owner: usize, answer: usize, to: usize) -> bool {
    let Step::Handler(op) = step else {
        return false;
    };
    matches!(op.as_ref(),Control::Resume{owner:id,source:None,answer:Some(x),dest:Some(y),wrap:true,
        after:None,args,between,hidden} if *id==owner && *x==answer && *y==to
        && args.is_empty() && between.is_empty() && hidden.is_empty())
}

fn finish(step: &Step, owner: usize, to: usize) -> bool {
    let Step::Handler(op) = step else {
        return false;
    };
    matches!(op.as_ref(),Control::Finish{owner:id,result:Some(n)} if *id==owner && *n==to)
}
