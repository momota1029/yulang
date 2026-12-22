//! §3c.1. Keep partially applied folds as values. Only the last
//! application enters the traversal and exposes the callback's row.
use super::*;

#[derive(Clone)]
pub(super) struct Partial {
    pub source: Data,
    pub seed: Option<Data>,
}

impl Driver<'_> {
    pub(super) fn fold_arg(
        &mut self,
        env: &Env,
        fold: Rc<Partial>,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let mut fold = Rc::unwrap_or_clone(fold);
        let Some(seed) = fold.seed.take() else {
            fold.seed = Some(arg);
            return Ok(Data::Fold(Rc::new(fold)));
        };
        if !arg.callable() {
            return Err(mismatch(site));
        }
        let (seed, start) = self.fold_initial(env, &mut fold.source, &arg, seed, site)?;
        let mut state = self.snapshot(&seed, site)?;
        open_accumulator(&mut state);
        self.traverse_from(fold.source, site, start, |d, item, _| {
            let result = d.fold_step(env, &arg, state.clone(), item, site)?;
            if !matches!(result, Data::Never(_)) {
                d.update_accumulator(&state, result, site)?;
            }
            Ok(())
        })?;
        Ok(state)
    }

    // Drop the temporaries used by the initial branch before lowering
    // a (possibly deeply nested) callback in the traversal.
    fn fold_initial(
        &mut self,
        env: &Env,
        source: &mut Data,
        arg: &Data,
        mut seed: Data,
        site: &Node,
    ) -> Check<(Data, usize)> {
        self.plan_empty(&mut seed, site);
        // An open Fold.item can become a product only at application.
        // As in list.map, the first actual callback result fixes the
        // loop registers. The empty branch never reads element zero.
        let empty = match &seed {
            Data::Sequence(i) => self.general_empty(*i),
            Data::Columns(xs) => xs.iter().all(|&i| self.general_empty(i)),
            _ => false,
        };
        if !empty {
            return Ok((seed, 0));
        }
        let (branch, item) = match source {
            Data::Record(Some(name), fields) => {
                let order = self.attached.projections(name, site)?;
                let Some(key) = order.first() else {
                    return Ok((seed, 0));
                };
                let item = fields.get(key).ok_or_else(|| mismatch(site))?.clone();
                return Ok((self.fold_step(env, arg, seed, item, site)?, 1));
            }
            Data::Range(range) => {
                // Freeze both ends before the callback. The loop resumes
                // at the successor of the very same first value.
                let range = Rc::make_mut(range);
                range.start = self.push(range.start.clone(), Event::Private);
                range.end = range.end.take().map(|v| self.push(v, Event::Private));
                let item = Data::Scalar(Base::Int, range.start.clone());
                let Some(past) = range.past(range.start.clone()) else {
                    return Ok((self.fold_step(env, arg, seed, item, site)?, 1));
                };
                let test = Expr::Branch(
                    Box::new(past),
                    Box::new(Expr::Literal(Value::Bit(false))),
                    Box::new(Expr::Literal(Value::Bit(true))),
                );
                (self.unless(Data::Scalar(Base::Bool, test), site)?, item)
            }
            Data::Columns(_) | Data::Sequence(_) => {
                let xs = match source {
                    Data::Columns(cols) => cols[0],
                    Data::Sequence(xs) => *xs,
                    _ => unreachable!(),
                };
                let zero = Expr::Literal(Value::Num(0.into()));
                let len = self.list_length(xs);
                let test = Expr::Binary(Op::Greater, Box::new(len), Box::new(zero.clone()));
                let branch = self.unless(Data::Scalar(Base::Bool, test), site)?;
                let item = if let Data::Columns(cols) = source {
                    let head = self.slot(zero);
                    cols.read(self, head, true)
                } else {
                    self.list_step(xs, zero)
                };
                (branch, item)
            }
            _ => return Ok((seed, 0)),
        };
        let first = self.fold_step(env, arg, seed.clone(), item, site)?;
        self.patch(branch);
        Ok((self.merge(branch, first, seed, site)?, 1))
    }

    fn fold_step(
        &mut self,
        env: &Env,
        arg: &Data,
        state: Data,
        item: Data,
        site: &Node,
    ) -> Check<Data> {
        let next = self.supply(env, arg.clone(), state, site)?;
        if matches!(next, Data::Never(_)) {
            return Ok(next);
        }
        self.supply(env, next, item, site)
    }

    // Back edges are also constraints, including through a tuple.
    // Freeze a tuple before any updates (the callback can swap slots).
    fn update_accumulator(&mut self, state: &Data, result: Data, site: &Node) -> Check<()> {
        match (state, result) {
            (
                Data::Inferred(Expr::Read(i), _),
                value @ (Data::Scalar(..) | Data::Inferred(..) | Data::Pending(_)),
            ) => {
                // A polymorphic reply can still be awaiting its layout.
                // Include it in the back edge before checking Step::Set.
                let (_, e) = self.scalar_input(value, site).scalar(site)?;
                let from = self.slot(e);
                self.exit_flow(from, i - 1);
                self.steps.push(Step::Set { to: i - 1, from });
                Ok(())
            }
            (Data::Tuple(xs), Data::Tuple(ys)) if xs.len() == ys.len() => {
                let frozen = ys
                    .iter()
                    .map(|v| self.snapshot(v, site))
                    .collect::<Check<Vec<_>>>()?;
                for (x, y) in xs.iter().zip(frozen) {
                    self.update_accumulator(x, y, site)?;
                }
                Ok(())
            }
            (_, v) => self.write(state, v, site),
        }
    }
}

fn open_accumulator(v: &mut Data) {
    match v {
        Data::Scalar(_, e) => *v = Data::Inferred(e.clone(), None),
        Data::Tuple(items) => {
            for item in Rc::make_mut(items) {
                open_accumulator(item);
            }
        }
        _ => (),
    }
}
