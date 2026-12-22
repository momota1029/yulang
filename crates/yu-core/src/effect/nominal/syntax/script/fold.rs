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
        let seed = self.planned_empty(seed, site);
        let mut state = self.snapshot(&seed, site)?;
        open_accumulator(&mut state);
        self.traverse(fold.source, site, |d, item, _| {
            let next = d.supply(env, arg.clone(), state.clone(), site)?;
            if matches!(next, Data::Never(_)) {
                return Ok(());
            }
            let result = d.supply(env, next, item, site)?;
            if !matches!(result, Data::Never(_)) {
                d.update_accumulator(&state, result, site)?;
            }
            Ok(())
        })?;
        Ok(state)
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
