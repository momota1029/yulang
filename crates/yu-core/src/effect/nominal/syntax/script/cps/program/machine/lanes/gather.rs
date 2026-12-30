//! Align immutable columns at the traversal boundary. Every index
//! belongs to the original list, after any offset from pattern matching.
//! A rejected gather has no observable evaluation, even on a dead arm.
use super::*;
use real::{inputs, traversal};

mod offset;
pub(super) use offset::repeat::Positions;
use offset::{Offset, Subscript};

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn carry_fields(
        &mut self,
        id: u32,
        up: &[V],
        seq: Src,
        fields: &[V],
    ) -> Option<V> {
        if !(2..=MAX_FIELDS).contains(&fields.len()) {
            return None;
        }
        let sequence = self.read(seq).ok()?;
        let (source, len) = Source::from(&sequence)?;
        let seeds: SmallVec<[Word; MAX_FIELDS]> =
            fields.iter().map(Word::number).collect::<Option<_>>()?;
        self.with_columns(id, up, &source, len, &seeds, None)
    }

    pub(in super::super) fn indexed<const MAP: bool>(
        &mut self,
        id: u32,
        up: &[V],
        sequence: Src,
        seed: Word,
    ) -> Option<V> {
        let sequence = self.read(sequence).ok()?;
        let (source, len) = Source::from(&sequence)?;
        let seeds = (!MAP).then_some(seed);
        self.with_columns(id, up, &source, len, seeds.as_slice(), None)
    }

    pub(in super::super) fn select_rows(
        &mut self,
        id: u32,
        up: &[V],
        seq: Src,
        dst: usize,
    ) -> Option<V> {
        let sequence = self.read(seq).ok()?;
        let (source, len) = Source::from(&sequence)?;
        let prefix = self.regs.get(dst)?.clone();
        self.with_columns(id, up, &source, len, &[], Some(&prefix))
    }

    pub(in super::super) fn with_columns(
        &mut self,
        id: u32,
        up: &[V],
        source: &Source,
        len: usize,
        seeds: &[Word],
        prefix: Option<&V>,
    ) -> Option<V> {
        // A packed filter with an empty seed can borrow all the
        // input words and write the selected prefix directly. Avoid
        // falling back to an element callback in the smaller partitions.
        if !(256..=MAX_CELLS).contains(&len)
            && !((16..256).contains(&len)
                && matches!(
                    source,
                    Source::Words(_) | Source::Reals(_) | Source::Bits(_)
                )
                && prefix.is_some_and(|seed| seed.len().ok() == Some(0)))
        {
            return None;
        }
        let bound =
            traversal::bind::<TRACE>(self.p, id, up, &self.globals, seeds.len(), prefix.is_some())?;
        let engine = self.lanes.get_or_insert_with(Default::default);
        let block = engine.aligned(&bound, source, 0..len, seeds, Goal::Values(prefix))?;
        if TRACE {
            self.report.grouped_steps += len;
            block.route.count(&mut self.report, len);
            self.report.nested_numeric += block.calls;
            self.report.numeric_calls += len + block.calls;
            self.report.calls +=
                len * (1 + usize::from(self.p.functions[id as usize].next.is_some())) + block.calls;
            self.report.tails += block.tails;
            if seeds.is_empty() && prefix.is_none() {
                self.report.mapped += len;
            } else {
                self.report.reduced += len;
            }
        }
        Some(block.result)
    }
}

pub(super) enum Goal<'a> {
    Values(Option<&'a V>),
    // An internal prefix length, or the original bit vector if the
    // predicate cannot be evaluated directly on the inputs.
    First,
}

impl Engine {
    pub(super) fn aligned(
        &mut self,
        bound: &traversal::Bound,
        source: &Source,
        window: std::ops::Range<usize>,
        initial: &[Word],
        goal: Goal<'_>,
    ) -> Option<Completed> {
        let prefix = match goal {
            Goal::Values(prefix) => prefix,
            Goal::First => None,
        };
        let len = window.len();
        let (cols, item) = Axis::prepare(source, window.start, len)?;
        let mut grid = Grid {
            rows: Axis::Range(0),
            cols,
            columns: SmallVec::new(),
            height: 1,
            width: len,
        };
        let mut budget = MAX_CELLS;
        if initial.is_empty() {
            budget = budget.checked_sub(len)?;
        }
        if matches!(grid.cols, Axis::Values(Cow::Owned(_))) {
            budget = budget.checked_sub(len)?;
        }
        const {
            assert!(inputs::LIMIT <= u32::BITS as usize);
        }
        let mut backwards = 0u32;
        let mut checked = 0u64;
        let mut words = [Word::Unit; real::SLOTS];
        for (input, &v) in bound.plan.inputs.iter().zip(&bound.values) {
            match input.kind {
                inputs::Kind::Value(k) => words[k as usize] = Word::number(v)?,
                inputs::Kind::Column(k, read) if item == Kind::Int => {
                    let index = read.map(|r| r.index);
                    let field = match read.and_then(|r| r.field) {
                        Some(i) => Some(bound.projections.get(i as usize)?),
                        None => None,
                    };
                    // Prove the progression once for all aligned reads.
                    if grid.columns.is_empty()
                        && let Axis::Values(xs) = &grid.cols
                        && let Some(first) = consecutive(xs)
                    {
                        grid.cols = Axis::Range(first);
                    }
                    let subscript = Subscript::resolve(bound, initial.len() as u8, read)?;
                    let (first, xs, reverse) =
                        align(v, field, &grid, subscript, &mut budget, self)?;
                    if reverse {
                        backwards |= 1 << grid.columns.len();
                    }
                    if let Some(pos) = index
                        && pos as usize != initial.len()
                    {
                        checked |= 1 << pos;
                    }
                    words[k as usize] = first;
                    grid.columns.push(xs);
                }
                inputs::Kind::Column(..) => return None,
                _ => (),
            }
        }
        let mut start = [0; MAX_FIELDS];
        let mut seeds = SmallVec::<[Kind; MAX_FIELDS]>::new();
        for (i, &v) in initial.iter().enumerate() {
            let kind = Kind::of(v)?;
            *start.get_mut(i)? = kind.pack(v)?;
            seeds.push(kind);
        }
        let skip = offset::unused(&bound.plan.code, checked);
        let code = Kernel::lower_checked(&bound.plan, &words, &seeds, item, None, skip)?;
        // A list cast in the step must preserve every earlier item,
        // including any already appended by another arm (PrefixCast).
        if bound
            .prefix_base
            .is_some_and(|base| code.result().base() != base)
        {
            return None;
        }
        let env = code.arguments(&words)?;
        if matches!(goal, Goal::First)
            && backwards == 0
            && let Some(n) = portable::first(&code, &grid, &env)
        {
            // As for the full mask, the caller charges just the
            // committed prefix, excluding the marked item.
            return Some(Completed {
                result: V::Small(i64::try_from(n).ok()?),
                route: Route::Streamed(0),
                calls: code.counts.0.checked_mul(len)?,
                tails: code.counts.1.checked_mul(len)?,
            });
        }
        if backwards != 0 {
            // A borrowed backwards slice is still in storage order.
            // Neither native execution nor exact column descriptions
            // may see it until its logical order has been restored.
            if prefix.is_none()
                && let Some(data) = portable::facing(&code, &grid, backwards)
            {
                return Some(Completed {
                    result: V::packed(Base::Float, data, None),
                    route: Route::Portable,
                    calls: code.counts.0.checked_mul(len)?,
                    tails: code.counts.1.checked_mul(len)?,
                });
            }
            for (i, xs) in grid.columns.iter_mut().enumerate() {
                if backwards & (1 << i) != 0 {
                    budget = budget.checked_sub(len)?;
                    let mut data = Vec::new();
                    data.try_reserve_exact(len).ok()?;
                    data.extend(xs.iter().rev().copied());
                    *xs = Cow::Owned(data);
                }
            }
        }
        // A projection is already materialized by the gather. Do not
        // elide a branch guard or checked arithmetic with an unused
        // result, even when the returned value is a bare column.
        if initial.is_empty()
            && prefix.is_none()
            && code.mask().is_none()
            && let Expr::Column(i) = code.nodes[code.outputs[0] as usize].op
            && code.nodes.iter().all(|n| {
                matches!(
                    n.op,
                    Expr::Item | Expr::Column(_) | Expr::Capture(_) | Expr::Fixed(_)
                )
            })
        {
            let base = code.result().base();
            let result = if let Cow::Borrowed(values) = &grid.columns[i as usize] {
                let mut data = Vec::new();
                data.try_reserve_exact(len).ok()?;
                data.extend_from_slice(values);
                let result = V::packed(base, data, None);
                // Keep the input grid intact for the same slice and
                // lifetime checks as an ordinary real map.
                if code.result() == Kind::Real {
                    let series = self.columns.describe(&code, &grid, &env, &[]);
                    let _ = self.columns.record(&result, series, &code, &grid, &env);
                }
                result
            } else {
                V::packed(
                    base,
                    grid.columns.swap_remove(i as usize).into_owned(),
                    None,
                )
            };
            return Some(Completed {
                result,
                route: Route::Portable,
                calls: code.counts.0.checked_mul(len)?,
                tails: code.counts.1.checked_mul(len)?,
            });
        }
        let mut out = Vec::new();
        if initial.is_empty() {
            let previous = if let Some(xs) = prefix {
                xs.len().ok()?
            } else {
                0
            };
            if previous > budget {
                return None;
            }
            out.try_reserve_exact(len.checked_add(previous)?).ok()?;
            if let Some(xs) = prefix
                && previous != 0
            {
                if previous == 1 {
                    out.push(code.result().pack(Word::number(&xs.at(0).ok()?)?)?);
                } else {
                    // A prefix can be a translated range. Reconstruct
                    // its words without allocating an integer per item.
                    let (data, count) = Source::from(xs)?;
                    for i in 0..count {
                        out.push(code.result().pack(data.word(i)?)?);
                    }
                }
            }
        }
        self.flat(&code, &grid, &env, start, out, bound.prepend)
    }
}

// A selected list of positions can still be a contiguous slice.
// The endpoint is only a cheap rejection. Compare every position,
// including duplicates, before using it as an arithmetic range.
fn consecutive(xs: &[i64]) -> Option<i64> {
    let first = *xs.first()?;
    if first.checked_add(i64::try_from(xs.len() - 1).ok()?)? != *xs.last()? {
        return None;
    }
    let mismatch = xs
        .iter()
        .enumerate()
        .fold(0, |bits, (i, &x)| bits | (first.wrapping_add(i as i64) ^ x));
    (mismatch == 0).then_some(first)
}

fn align<'a>(
    column: &'a V,
    field: Option<&Projection>,
    grid: &Grid,
    mut subscript: Subscript,
    budget: &mut usize,
    engine: &mut Engine,
) -> Option<(Word, Cow<'a, [i64]>, bool)> {
    let (indices, n) = (&grid.cols, grid.width);
    let (source, len) = Source::from(column)?;
    // Source::word requires a proven in-bounds index. In particular
    // never use a signed-to-unsigned cast to subslice a packed row.
    if n >= portable::WIDTH
        && let (None, Axis::Range(lo)) = (field, indices)
        && let Source::Words(xs) | Source::Bits(xs) | Source::Reals(xs) = &source
    {
        match subscript {
            Subscript::Expression(expr) => {
                *budget = budget.checked_sub(n)?;
                let (first, values) = engine.addresses.read(
                    &mut engine.portable,
                    expr,
                    grid.columns.len(),
                    *lo,
                    n,
                    xs,
                )?;
                return Some((source.word(first)?, Cow::Owned(values), false));
            }
            Subscript::Divide(op, divisor) if *lo >= 0 && divisor > 0 => {
                *budget = budget.checked_sub(n)?;
                let (first, values) = offset::repeat::divided(op, divisor, *lo, n, xs)?;
                return Some((source.word(first)?, Cow::Owned(values), false));
            }
            _ => (),
        }
    }
    let linear = subscript.linear();
    let mut index = |i: usize| {
        let x = match indices {
            Axis::Range(lo) => lo.checked_add(i as i64)?,
            Axis::Values(xs) => *xs.get(i)?,
        };
        let k = subscript.position(x)?;
        (k < len).then_some(k)
    };
    let start = index(0)?;
    if let Some(field) = field {
        // Keep the gather private until every row and scalar agrees.
        // A failed access, variant, deferred value or large integer
        // leaves the entire window to the interpreter.
        let Source::Flat(rows, skip) = source else {
            return None;
        };
        *budget = budget.checked_sub(n)?;
        // Rows with the same layout share one field number. Never
        // assume that later records use the first row's field order.
        let first = rows.get(skip + start)?;
        let resolved = match (field, first) {
            (Projection::Named(name), V::Struct(data, _)) => {
                Some((&data.layout, data.layout.field(name).ok()?))
            }
            _ => None,
        };
        let read = |row: &V| {
            let value = match (field, row, resolved) {
                (Projection::Named(_), V::Struct(data, _), Some((layout, i)))
                    if Arc::ptr_eq(layout, &data.layout) =>
                {
                    data.fields.get(i)?
                }
                (Projection::Named(name), _, _) => row.named_field(name).ok()?,
                (Projection::Item(k), V::Tuple(xs, _), _) => xs.get(*k)?,
                (Projection::Item(k), V::Struct(data, _), _) => data.fields.get(*k)?,
                _ => return None,
            };
            Word::number(value)
        };
        let sample = read(first)?;
        let kind = Kind::of(sample)?;
        let mut data = Vec::new();
        data.try_reserve_exact(n).ok()?;
        if matches!(
            (indices, linear),
            (Axis::Range(_), Some(Offset::Forward(_)))
        ) {
            // The first and last checked addresses bound the entire
            // increasing unit-stride window, including a deque wrap.
            let last = index(n.checked_sub(1)?)?;
            for row in rows.range(skip + start..=skip + last) {
                data.push(kind.pack(read(row)?)?);
            }
        } else {
            for i in 0..n {
                data.push(kind.pack(read(rows.get(skip + index(i)?)?)?)?);
            }
        }
        return Some((sample, Cow::Owned(data), false));
    }
    let sample = source.word(start)?;
    if let (Axis::Range(lo), Some(offset)) = (indices, linear)
        && let Source::Words(xs) | Source::Bits(xs) | Source::Reals(xs) = source
    {
        // ShiftedIndices.forward and backward. The checked slice
        // contains every position, including on an offset view.
        lo.checked_add(i64::try_from(n.checked_sub(1)?).ok()?)?;
        return match offset {
            Offset::Forward(_) => Some((
                sample,
                Cow::Borrowed(xs.get(start..start.checked_add(n)?)?),
                false,
            )),
            Offset::Backward(_) => {
                let end = start.checked_add(1)?;
                let slice = xs.get(end.checked_sub(n)?..end)?;
                Some((sample, Cow::Borrowed(slice), true))
            }
        };
    }
    *budget = budget.checked_sub(n)?;
    let kind = Kind::of(sample)?;
    let mut data = Vec::new();
    data.try_reserve_exact(n).ok()?;
    if let (Axis::Values(ids), Some(offset)) = (indices, linear)
        && let Source::Words(xs) | Source::Bits(xs) | Source::Reals(xs) = source
    {
        let ids = ids.get(..n)?;
        match offset {
            Offset::Forward(0) => gather(&mut data, ids, |i| {
                xs.get(usize::try_from(i).ok()?).copied()
            }),
            Offset::Forward(delta) => gather(&mut data, ids, |i| {
                xs.get(Offset::Forward(delta).position(i)?).copied()
            }),
            Offset::Backward(pivot) => gather(&mut data, ids, |i| {
                xs.get(Offset::Backward(pivot).position(i)?).copied()
            }),
        }?;
    } else {
        for i in 0..n {
            data.push(kind.pack(source.word(index(i)?)?)?);
        }
    }
    Some((sample, Cow::Owned(data), false))
}

#[test]
fn matching_endpoints_do_not_imply_contiguous_indices() {
    for first in [i64::MIN, -100, 0, i64::MAX - 520] {
        let mut xs = (0..521).map(|i| first + i).collect::<Vec<_>>();
        assert_eq!(consecutive(&xs), Some(first));
        xs.swap(10, 499);
        assert_eq!(consecutive(&xs), None);
        xs[10] = xs[11];
        assert_eq!(consecutive(&xs), None);
    }
    assert_eq!(consecutive(&[i64::MAX, i64::MIN]), None);
    assert_eq!(consecutive(&[]), None);
}

// Keep input order and check each translated index, including
// duplicates. A failed read discards the entire local result.
fn gather(data: &mut Vec<i64>, ids: &[i64], read: impl Fn(i64) -> Option<i64>) -> Option<()> {
    let (groups, rest) = ids.as_chunks::<4>();

    let start = data.len();
    let slots = data.spare_capacity_mut().get_mut(..ids.len())?;
    let (blocks, tail) = slots.as_chunks_mut::<4>();
    for (block, &[a, b, c, d]) in blocks.iter_mut().zip(groups) {
        block.write_copy_of_slice(&[read(a)?, read(b)?, read(c)?, read(d)?]);
    }
    for (out, &i) in tail.iter_mut().zip(rest) {
        out.write(read(i)?);
    }
    // SAFETY: ids and slots have the same length. Both complete
    // groups and the remainder are initialized before committing.
    // A failed read above leaves the original length unchanged.
    unsafe { data.set_len(start + ids.len()) };
    Some(())
}

#[test]
fn grouped_index_reads_check_every_position_and_remainder() {
    let input = [0, -11, i64::MAX, i64::MIN, 4, 55, 6];
    let read = |i| input.get(usize::try_from(i).ok()?).copied();
    assert_eq!(gather(&mut Vec::new(), &[0], read), None);
    for len in 0..=32 {
        let mut indices = (0..len).map(|i| (3 * i % 7) as i64).collect::<Vec<_>>();
        let mut data = vec![42];
        data.reserve_exact(len);
        assert_eq!(gather(&mut data, &indices, read), Some(()));
        assert_eq!(data[0], 42);
        assert_eq!(
            data[1..],
            indices
                .iter()
                .map(|&i| input[i as usize])
                .collect::<Vec<_>>()
        );
        for at in 0..len {
            let initial = indices[at];
            for bad in [-1, 7, i64::MAX, i64::MIN] {
                indices[at] = bad;
                let mut out = vec![99];
                out.reserve_exact(len);
                assert_eq!(gather(&mut out, &indices, read), None);
                assert_eq!(out, [99]);
            }
            indices[at] = initial;
        }
    }
}
