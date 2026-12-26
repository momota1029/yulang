//! CompoundAndMap.map_trace, FoldColumns.pack_fold and OrderedLoops.fill_eq.
//! A constant map with no calls or effects appends a singleton to each
//! output on every iteration. Build the packed columns directly, keeping
//! a separately evaluated first item if the fold already ran once.
use super::*;
use lists::{List, Op as L};
use row::Element;

#[derive(Clone)]
pub(super) struct Plan {
    fields: Box<[Field]>,
    next: usize,
}

#[derive(Clone)]
struct Field {
    literal: Value,
    item: usize,
    singleton: usize,
    joined: usize,
    state: usize,
}

impl Check<'_> {
    pub(super) fn fill(
        &self,
        steps: &[Step],
        index: usize,
        bound: Bound,
        test: usize,
        next: usize,
    ) -> Option<Plan> {
        // One literal and pack per column, then the appends, then the
        // simultaneous assignment. All temporary slots are distinct.
        let width = steps.len() / 4;
        if width == 0 || !steps.len().is_multiple_of(4) {
            return None;
        }
        let (items, rest) = steps.split_at(2 * width);
        let (joins, writes) = rest.split_at(width);
        let mut fields = Vec::new();
        let mut previous = test;
        let mut last_join = test;
        let mut last_state = None;
        for ((pair, join), write) in items.chunks_exact(2).zip(joins).zip(writes) {
            let [Step::Eval(item), Step::List(pack)] = pair else {
                return None;
            };
            let (Step::List(join), Step::Set { to, from }) = (join, write) else {
                return None;
            };
            if *to >= index
                || bound.depends_on(*to)
                || last_state.is_some_and(|old| old >= *to)
                || !(previous < *item && *item < pack.to && last_join < join.to && join.to < next)
                || !(self.private)(*item)
                || pack.cast.is_some()
                || join.cast.is_some()
                || project::singleton(&pack.op)? != *item
                || !matches!(join.op, L::Append(a,b) if a == *to && b == pack.to)
                || join.to != *from
            {
                return None;
            }
            let [I::Push(value), I::Return] = self.code(*item)? else {
                return None;
            };
            let base = match value {
                Value::Num(n) if i64::try_from(n).is_ok() => Base::Int,
                Value::Float(_) => Base::Float,
                _ => return None,
            };
            if ![*item, pack.to, join.to, *to]
                .into_iter()
                .all(|i| self.typed(i, base))
            {
                return None;
            }
            fields.push(Field {
                literal: value.clone(),
                item: *item,
                singleton: pack.to,
                joined: join.to,
                state: *to,
            });
            previous = pack.to;
            last_join = join.to;
            last_state = Some(*to);
        }
        (previous < fields[0].joined).then(|| Plan {
            fields: fields.into(),
            next,
        })
    }
}

impl Plan {
    pub(super) fn run(
        &self,
        cells: &mut [Slot],
        choices: &mut Choices,
        count: usize,
        staged: bool,
    ) -> Option<bool> {
        // A range may be much larger than an addressable array. Limit
        // speculative eager allocation to 64 MiB across all columns.
        if count > (1 << 23) / self.fields.len() {
            return Some(false);
        }
        let mut outputs = Vec::with_capacity(self.fields.len());
        for field in &self.fields {
            let Slot::List(old) = cells.get(field.state)? else {
                return Some(false);
            };
            if old.len() != usize::from(staged) || old.selected().is_some() {
                return Some(false);
            }
            let seed = if staged { old.slice().first() } else { None };
            let Some(xs) = field.repeat(count, seed) else {
                return Some(false);
            };
            outputs.push(xs);
        }
        // Reproduce the last iteration's temporaries as well as its
        // outputs. All reads and fallible conversions preceded any write.
        for (field, xs) in self.fields.iter().zip(outputs) {
            *choices.destination(cells, field.item)? = Slot::scalar(field.literal.clone());
            *choices.destination(cells, field.singleton)? =
                Slot::List(List::one(field.literal.clone()));
            *choices.destination(cells, field.joined)? = Slot::List(xs.clone());
            *choices.destination(cells, field.state)? = Slot::List(xs);
        }
        *choices.destination(cells, self.next)? = Slot::scalar(Value::Num(count.into()));
        #[cfg(test)]
        RUNS.set(RUNS.get() + 1);
        Some(true)
    }
}

impl Field {
    fn repeat(&self, count: usize, seed: Option<&Value>) -> Option<List> {
        fn build<T: Element>(
            count: usize,
            seed: Option<&Value>,
            literal: &Value,
        ) -> Option<Vec<T>> {
            let mut xs = Vec::new();
            xs.try_reserve_exact(count).ok()?;
            if let Some(first) = seed {
                xs.push(T::literal(first)?);
            }
            xs.resize(count, T::literal(literal)?);
            Some(xs)
        }
        match self.literal {
            Value::Num(_) => Some(List::ints(build(count, seed, &self.literal)?)),
            Value::Float(_) => Some(List::floats(build(count, seed, &self.literal)?)),
            _ => None,
        }
    }
}

#[cfg(test)]
thread_local! {
    static RUNS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
impl Step {
    pub(crate) fn test_fill_runs<T>(run: impl FnOnce() -> T) -> (T, usize) {
        let before = RUNS.get();
        let result = run();
        (result, RUNS.get() - before)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keep_precomputed_seed_and_last_temporary_values() {
        let plan = Plan {
            fields: [Field {
                literal: Value::float(1.25),
                state: 0,
                item: 1,
                singleton: 2,
                joined: 3,
            }]
            .into(),
            next: 4,
        };
        let mut cells = vec![Slot::scalar(Value::Bit(false)); 5];
        cells[0] = Slot::List(List::floats(vec![-0.0]));
        assert_eq!(
            plan.run(&mut cells, &mut Choices::default(), 3, true),
            Some(true)
        );
        for i in [0, 3] {
            let Slot::List(xs) = &cells[i] else { panic!() };
            assert_eq!(xs.slice(), [-0.0, 1.25, 1.25].map(Value::float));
        }
        assert_eq!(cells[1].atom().unwrap().value, Value::float(1.25));
        let Slot::List(xs) = &cells[2] else { panic!() };
        assert_eq!(xs.slice(), [Value::float(1.25)]);
        assert_eq!(cells[4].atom().unwrap().value, Value::Num(3.into()));
    }

    #[test]
    fn oversized_output_and_late_wide_seed_leave_all_slots_intact() {
        let plan = Plan {
            fields: [0, 1]
                .map(|i| Field {
                    literal: Value::Num(7.into()),
                    state: i,
                    item: 2 + i * 2,
                    singleton: 3 + i * 2,
                    joined: 6 + i,
                })
                .into(),
            next: 8,
        };
        for (count, second) in [((1 << 22) + 1, 2u64), (3, u64::MAX)] {
            let mut cells = vec![Slot::scalar(Value::Bit(false)); 9];
            for (i, n) in [1, second].into_iter().enumerate() {
                cells[i] = Slot::List(List::one(Value::Num(n.into())));
            }
            assert_eq!(
                plan.run(&mut cells, &mut Choices::default(), count, true),
                Some(false)
            );
            for (i, n) in [1, second].into_iter().enumerate() {
                let Slot::List(xs) = &cells[i] else { panic!() };
                assert_eq!(xs.slice(), [Value::Num(n.into())]);
            }
            assert!(
                cells[2..]
                    .iter()
                    .all(|x| x.atom().unwrap().value == Value::Bit(false))
            );
        }
    }
}
