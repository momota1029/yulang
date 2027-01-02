//! Make an owned copy of the supported register tape. The observer never
//! publishes the copy, even if its normalized encoding matches exactly.
use super::*;
use crate::recursive::branch::lists::Op as ListOp;

pub(super) struct Image {
    pub(super) cells: Vec<Expr>,
    pub(super) events: Vec<Event>,
    pub(super) steps: Vec<Step>,
    pub(super) value: Data,
}

type Moved<T> = Result<T, &'static str>;

impl Image {
    pub(super) fn capture(d: &Driver<'_>, b: &Mark, value: &Data) -> Moved<Self> {
        let cells = d.cells.tail(b.cell).ok_or("gap")?;
        let events = d.publish.get(b.cell..).ok_or("publish")?;
        let steps = d.steps.get(b.pc..).ok_or("steps")?;
        if cells.len() != events.len() {
            return Err("publish");
        }
        Self::copy(cells, events, steps, value, Ok, Ok)
    }

    pub(super) fn moved(
        &self,
        cell: impl Fn(usize) -> Moved<usize> + Copy,
        pc: impl Fn(usize) -> Moved<usize> + Copy,
    ) -> Moved<Self> {
        Self::copy(
            &self.cells,
            &self.events,
            &self.steps,
            &self.value,
            cell,
            pc,
        )
    }

    fn copy(
        cells: &[Expr],
        events: &[Event],
        steps: &[Step],
        value: &Data,
        cell: impl Fn(usize) -> Moved<usize> + Copy,
        pc: impl Fn(usize) -> Moved<usize> + Copy,
    ) -> Moved<Self> {
        let cells = cells.iter().map(|x| expr(x, cell)).collect::<Moved<_>>()?;
        let events = events.iter().map(|x| event(x, pc)).collect::<Moved<_>>()?;
        let steps = steps
            .iter()
            .map(|x| step(x, cell, pc))
            .collect::<Moved<_>>()?;
        let value = data(value, cell, &mut 512)?;
        Ok(Self {
            cells,
            events,
            steps,
            value,
        })
    }
}

// EvalRange, primitive results and nonempty list spans represent a
// contiguous group with one address. Check the full image of the group.
fn contiguous(start: usize, len: usize, cell: impl Fn(usize) -> Moved<usize>) -> Moved<usize> {
    if len == 0 || len > 8192 {
        return Err("span-size");
    }
    let first = cell(start)?;
    for n in 1..len {
        if cell(start.checked_add(n).ok_or("span-overflow")?)?
            != first.checked_add(n).ok_or("span-overflow")?
        {
            return Err("noncontiguous");
        }
    }
    Ok(first)
}

fn expr(x: &Expr, cell: impl Fn(usize) -> Moved<usize> + Copy) -> Moved<Expr> {
    let sub = |v: &Expr| expr(v, cell).map(Box::new);
    Ok(match x {
        Expr::Read(i) => Expr::Read(
            cell(i.checked_sub(1).ok_or("read-zero")?)?
                .checked_add(1)
                .ok_or("read-overflow")?,
        ),
        Expr::Literal(v) => Expr::Literal(v.clone()),
        Expr::Binary(op, a, b) => Expr::Binary(*op, sub(a)?, sub(b)?),
        Expr::Numeric(op, t, a, b) => Expr::Numeric(*op, *t, sub(a)?, sub(b)?),
        Expr::Ascribe(u, a) => Expr::Ascribe(*u, sub(a)?),
        Expr::Display(a) => Expr::Display(sub(a)?),
        Expr::Abort(a) => Expr::Abort(sub(a)?),
        Expr::Format(spec, a) => Expr::Format(spec.clone(), sub(a)?),
        Expr::Branch(c, a, b) => Expr::Branch(sub(c)?, sub(a)?, sub(b)?),
        Expr::Select(arms, b) => {
            let arms = arms
                .iter()
                .map(|(c, a)| Ok((expr(c, cell)?, expr(a, cell)?)))
                .collect::<Moved<_>>()?;
            Expr::Select(arms, sub(b)?)
        }
        Expr::Index(span, arg) => {
            let mut span = *span;
            if span.count > 0 {
                span.start = contiguous(span.start, span.count, cell)?;
            }
            Expr::Index(span, sub(arg)?)
        }
        _ => return Err("image-expression"),
    })
}

fn event(x: &Event, pc: impl Fn(usize) -> Moved<usize>) -> Moved<Event> {
    use lists::Writer;
    Ok(match x {
        Event::Private => Event::Private,
        Event::List { writer, tag } => Event::List {
            writer: match *writer {
                Some(Writer::Build(i)) => Some(Writer::Build(pc(i)?)),
                Some(Writer::View(i)) => Some(Writer::View(pc(i)?)),
                Some(Writer::EmptyBuild(i)) => Some(Writer::EmptyBuild(pc(i)?)),
                other @ (None
                | Some(Writer::Fixed(_) | Writer::EmptyCapture(_) | Writer::Empty)) => other,
            },
            tag: *tag,
        },
        _ => return Err("image-event"),
    })
}

fn step(
    x: &Step,
    cell: impl Fn(usize) -> Moved<usize> + Copy,
    pc: impl Fn(usize) -> Moved<usize>,
) -> Moved<Step> {
    Ok(match x {
        Step::Eval(i) => Step::Eval(cell(*i)?),
        Step::EvalRange { start, end } => {
            let len = end.checked_sub(*start).ok_or("range")?;
            let start = contiguous(*start, len, cell)?;
            Step::EvalRange {
                start,
                end: start.checked_add(len).ok_or("range-overflow")?,
            }
        }
        Step::Set { to, from } => Step::Set {
            to: cell(*to)?,
            from: cell(*from)?,
        },
        Step::Jump(i) => Step::Jump(pc(*i)?),
        Step::Unless { test, target } => Step::Unless {
            test: cell(*test)?,
            target: pc(*target)?,
        },
        Step::Switch { index, targets } => Step::Switch {
            index: cell(*index)?,
            targets: targets.iter().copied().map(pc).collect::<Moved<_>>()?,
        },
        Step::Primitive(call) => {
            let mut call = call.clone();
            let (input, output) = call.op.signature();
            for i in call.args.get_mut(..input.len()).ok_or("primitive-input")? {
                *i = cell(*i)?;
            }
            call.result = contiguous(call.result, output.len(), cell)?;
            Step::Primitive(call)
        }
        Step::List(inst) => {
            let mut inst = inst.clone();
            inst.to = cell(inst.to)?;
            match &mut inst.op {
                ListOp::Alias(i) | ListOp::Length(i) | ListOp::Flatten(i) => *i = cell(*i)?,
                ListOp::Read(a, b)
                | ListOp::Walk(a, b)
                | ListOp::Append(a, b)
                | ListOp::Range(a, b) => {
                    *a = cell(*a)?;
                    *b = cell(*b)?;
                }
                ListOp::Pack(ids) | ListOp::Concat(ids) | ListOp::Lengths(ids) => {
                    for i in ids {
                        *i = cell(*i)?;
                    }
                }
                ListOp::Select { test, yes, no } => {
                    *test = cell(*test)?;
                    *yes = cell(*yes)?;
                    *no = cell(*no)?;
                }
                ListOp::Texts(_) => (),
                _ => return Err("image-list"),
            }
            Step::List(inst)
        }
        _ => return Err("image-step"),
    })
}

fn data(v: &Data, cell: impl Fn(usize) -> Moved<usize> + Copy, budget: &mut usize) -> Moved<Data> {
    *budget = budget.checked_sub(1).ok_or("output-size")?;
    Ok(match v {
        Data::Scalar(b, e) => Data::Scalar(*b, expr(e, cell)?),
        Data::Inferred(e, b) => Data::Inferred(expr(e, cell)?, *b),
        Data::Sequence(i) => Data::Sequence(cell(*i)?),
        Data::Tuple(xs) => {
            let values = xs
                .iter()
                .map(|x| data(x, cell, budget))
                .collect::<Moved<Vec<_>>>()?;
            Data::Tuple(values.into())
        }
        Data::Record(owner, fields) => {
            let values = fields
                .iter()
                .map(|(k, x)| Ok((k.clone(), data(x, cell, budget)?)))
                .collect::<Moved<_>>()?;
            Data::Record(owner.clone(), Rc::new(values))
        }
        Data::Never(x) => Data::Never(x.as_ref().map(|x| expr(x, cell)).transpose()?),
        _ => return Err("image-output"),
    })
}
