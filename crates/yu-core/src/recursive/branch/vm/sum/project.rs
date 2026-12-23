//! A list-producing loop over one packed column. Start with an empty
//! output or preserve a separately computed seed, including its effects.
use super::*;
use lists::{List, Op as L, sum::Column};
use row::{Element, Expr};

#[derive(Clone)]
pub(super) struct Map {
    column: usize,
    first: Option<usize>,
    out: usize,
    body: Body,
}

// Only a map has a verified write set including the accumulator.
// A nondeterministic collector still accepts row-only projections.
#[derive(Clone)]
enum Body {
    Row(Projection),
    Scale(scale::Scale),
}

#[derive(Clone)]
pub(super) enum Projection {
    Int(Expr<i64>),
    Float(Expr<f64>),
}

impl Check<'_> {
    pub(super) fn map(
        &self,
        pc: usize,
        steps: &[Step],
        row: &[(usize, usize)],
        index: usize,
        bound: Bound,
        next: usize,
    ) -> Option<Map> {
        let [(item, column)] = *row else { return None };
        let [
            prefix @ ..,
            Step::List(pack),
            Step::List(append),
            Step::Set {
                to: out,
                from: output,
            },
        ] = steps
        else {
            return None;
        };
        let L::Append(previous, singleton_slot) = append.op else {
            return None;
        };
        if singleton_slot != pack.to
            || append.to != *output
            || append.cast.is_some()
            || *out >= index
            || column == *out
            || bound.depends_on(*out)
            || !(item < pack.to && pack.to < append.to && append.to < next)
        {
            return None;
        }
        // A fold appends to its state directly. An explicit seeded loop
        // must also check and clear the first-row flag, then read an alias.
        let (first, lower, expr) = if previous == *out {
            (None, item, prefix)
        } else {
            let [
                Step::Eval(flag),
                Step::Unless { test, target },
                Step::Eval(clear),
                Step::Set { to: first, from },
                Step::Jump(join),
                Step::List(old),
                expr @ ..,
            ] = prefix
            else {
                return None;
            };
            if *target != pc + 5
                || *join != pc + steps.len()
                || test != flag
                || from != clear
                || !matches!(self.code(*flag)?, [I::Capture(i),I::Return] if i==first)
                || !matches!(self.code(*clear)?, [I::Push(Value::Bit(false)), I::Return])
                || !(self.private)(*flag)
                || !(self.private)(*clear)
                || ![first, flag, clear]
                    .iter()
                    .all(|i| self.typed(**i, Base::Bool))
                || !matches!(old.op,L::Alias(i) if i==*out)
                || old.cast.is_some()
                || previous != old.to
                || *first >= index
                || *first == *out
                || bound.depends_on(*first)
                || !(item < *flag && flag < clear && *clear < old.to && old.to < pack.to)
            {
                return None;
            }
            (Some(*first), old.to, expr)
        };
        let result = singleton(&pack.op)?;
        // All remaining steps must be private computations. Packing
        // a Float product as Float already has the desired representation.
        let (body, base) = if let [Step::Eval(id)] = expr
            && matches!(pack.cast, None | Some(Base::Float))
            && *id == result
            && lower < result
            && result < pack.to
            && (self.private)(result)
            && let Some(scale) = self.scale(result, item, index)
            && !matches!(scale.weight, scale::Weight::Cell(i) if first == Some(i) || [*out, column].contains(&i))
            && [column, item, result]
                .iter()
                .all(|&i| self.typed(i, Base::Float))
        {
            (Body::Scale(scale), Base::Float)
        } else {
            if pack.cast.is_some() {
                return None;
            }
            let body = self.projection(expr, item, column, result, lower, pack.to)?;
            let base = body.base();
            (Body::Row(body), base)
        };
        if ![previous, pack.to, append.to, *out]
            .iter()
            .all(|&i| self.typed(i, base))
        {
            return None;
        }
        Some(Map {
            column,
            first,
            out: *out,
            body,
        })
    }

    // Only the given row can be referenced. Verify each temporary,
    // including its publication mode, before erasing the bindings.
    pub(super) fn projection(
        &self,
        expr: &[Step],
        item: usize,
        column: usize,
        result: usize,
        mut lower: usize,
        upper: usize,
    ) -> Option<Projection> {
        for step in expr {
            let Step::Eval(id) = step else { return None };
            if *id <= lower || *id >= upper || !(self.private)(*id) {
                return None;
            }
            lower = *id;
        }
        let source = |slot| (slot == item).then_some(0);
        let (temps, code) = if expr.is_empty() && result == item {
            (&[][..], &[I::Capture(item)][..])
        } else {
            let [temps @ .., Step::Eval(last)] = expr else {
                return None;
            };
            if result != *last {
                return None;
            }
            let [code @ .., I::Return] = self.code(result)? else {
                return None;
            };
            (temps, code)
        };
        let same = |base| [column, item, result].iter().all(|&i| self.typed(i, base));
        if same(Base::Int) {
            Some(Projection::Int(Expr::lower(self, temps, code, source)?))
        } else if same(Base::Float) {
            Some(Projection::Float(Expr::lower(self, temps, code, source)?))
        } else {
            None
        }
    }
}

pub(super) fn singleton(op: &L) -> Option<usize> {
    let (L::Pack(ids) | L::PackInts(ids) | L::PackFloats(ids)) = op else {
        return None;
    };
    let [item] = ids[..] else { return None };
    Some(item)
}

impl Map {
    pub(super) fn run(
        &self,
        cells: &mut [Slot],
        choices: &mut Choices,
        end: usize,
        staged: bool,
    ) -> Option<bool> {
        let (Slot::List(xs), Slot::List(out)) = (&cells[self.column], &cells[self.out]) else {
            return Some(false);
        };
        if xs.len().checked_sub(1) != Some(end) {
            return Some(false);
        }
        let seed = match (self.first, staged) {
            (Some(first), false)
                if out.len() == 1 && matches!(cells[first].atom()?.value, Value::Bit(true)) =>
            {
                Some(&out.slice()[0])
            }
            (None, false) if out.len() == 0 => None,
            (None, true) if out.len() == 1 => Some(&out.slice()[0]),
            _ => return Some(false),
        };
        let Some(input) = xs.column(end) else {
            return Some(false);
        };
        let result = match &self.body {
            Body::Row(body) => body.collect(input, seed, None),
            Body::Scale(scale) => scale.collect(input, seed, cells),
        };
        let Some(result) = result else {
            return Some(false);
        };
        *choices.destination(cells, self.out)? = Slot::List(result);
        if let Some(first) = self.first {
            *choices.destination(cells, first)? = Slot::scalar(Value::Bit(false));
        }
        Some(true)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Filter {
    Greater(i64),
    Less(i64),
    Equal(i64),
}

impl Filter {
    fn keep(self, x: i64) -> bool {
        match self {
            Self::Greater(k) => x > k,
            Self::Less(k) => x < k,
            Self::Equal(k) => x == k,
        }
    }
}

impl Projection {
    fn base(&self) -> Base {
        match self {
            Self::Int(_) => Base::Int,
            Self::Float(_) => Base::Float,
        }
    }

    pub(super) fn collect(
        &self,
        input: Column<'_>,
        seed: Option<&Value>,
        filter: Option<Filter>,
    ) -> Option<List> {
        let columns = [input];
        let start = usize::from(seed.is_some());
        match (self, input) {
            (Self::Int(expr), Column::Int(xs)) => {
                let mut kernel = expr.bind(&columns)?;
                let mut values = Vec::new();
                let mut words = if filter.is_some() {
                    Vec::new()
                } else {
                    Vec::with_capacity(xs.len())
                };
                if let Some(seed) = seed {
                    words.push(i64::literal(seed)?);
                }
                #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                if filter.is_none() && xs.len() >= 65_536 && super::native::enabled() {
                    words.resize(xs.len(), 0);
                    if super::native::map(expr, &xs[start..], &mut words[start..]) {
                        return Some(List::ints(words));
                    }
                    // The kernel may have written part of the output.
                    // Keep only the seed, then run the checked VM.
                    words.truncate(start);
                }
                let mut wide = Vec::new();
                for (i, &x) in xs.iter().enumerate().skip(start) {
                    if filter.is_some_and(|f| !f.keep(x)) {
                        continue;
                    }
                    match kernel.eval(i, &columns) {
                        Some(n) if values.is_empty() => words.push(n),
                        Some(n) => values.push(Value::Num(n.into())),
                        None => {
                            if values.is_empty() {
                                values.extend(
                                    std::mem::take(&mut words)
                                        .into_iter()
                                        .map(|n| Value::Num(n.into())),
                                );
                            }
                            values.push(Value::Num(kernel.wide(i, &columns, &mut wide)?));
                        }
                    }
                }
                Some(if values.is_empty() {
                    List::ints(words)
                } else {
                    List::leaf(values)
                })
            }
            (Self::Float(expr), Column::Float(xs)) if filter.is_none() => {
                let mut kernel = expr.bind(&columns)?;
                let mut values = Vec::with_capacity(xs.len());
                if let Some(seed) = seed {
                    values.push(f64::literal(seed)?);
                }
                for i in start..xs.len() {
                    values.push(kernel.eval(i, &columns)?);
                }
                Some(List::floats(values))
            }
            _ => None,
        }
    }
}
