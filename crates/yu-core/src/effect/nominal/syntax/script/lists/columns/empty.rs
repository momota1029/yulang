//! Empty sublists have no values from which to recover a row shape.
//! A row length, zero or otherwise, is data and must survive a change
//! of payload representation.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Completion {
    Literal,
    Annotated,
}

impl Completion {
    pub(super) fn accepts(self, d: &Driver<'_>, i: usize) -> bool {
        match self {
            Self::Literal => d.general_empty(i),
            // A written type fixes the shared center (§4.7). Its empty
            // view can be built without changing the original writer.
            Self::Annotated => d.known_empty(i) && d.fixed_list(i).is_none(),
        }
    }
}

// Find a candidate layout, then check each differing leaf against its
// writer. A scalar already containing values is never a wildcard.
pub(super) fn combine(left: &RowShape, right: &RowShape) -> Option<RowShape> {
    use RowShape::*;
    Some(match (left, right) {
        (Leaf, x) | (x, Leaf) => x.clone(),
        (Unit, Unit) => Unit,
        (Bytes, Bytes) => Bytes,
        (Path, Path) => Path,
        (Char, Char) => Char,
        (List(a), List(b)) => List(Rc::new(combine(a, b)?)),
        (Opt(a), Opt(b)) => Opt(Rc::new(combine(a, b)?)),
        (Tuple(a), Tuple(b)) if a.len() == b.len() => Tuple(
            a.iter()
                .zip(b.iter())
                .map(|(a, b)| combine(a, b))
                .collect::<Option<_>>()?,
        ),
        (Record(a, xs), Record(b, ys)) if a == b && xs.len() == ys.len() => Record(
            a.clone(),
            xs.iter()
                .zip(ys.iter())
                .map(|((k, x), (l, y))| {
                    (k == l).then_some(())?;
                    Some((k.clone(), combine(x, y)?))
                })
                .collect::<Option<_>>()?,
        ),
        _ => return None,
    })
}

fn expand(
    d: &mut Driver<'_>,
    mode: Completion,
    source: &RowShape,
    target: &RowShape,
    slots: &mut impl Iterator<Item = usize>,
    out: &mut Vec<usize>,
) -> Option<()> {
    use RowShape::*;
    match (source, target) {
        (Leaf, Leaf) | (Unit, Unit) | (Char, Char) => out.push(slots.next()?),
        (Bytes, Bytes) | (Path, Path) => out.extend([slots.next()?, slots.next()?]),
        (Leaf, _) if mode.accepts(d, slots.next()?) => {
            out.extend(
                (0..target.width()).map(|_| d.emit_list(ListOp::Pack(Vec::new()), center(&[]))),
            );
        }
        (List(x), List(y)) | (Opt(x), Opt(y)) => {
            out.push(slots.next()?);
            expand(d, mode, x, y, slots, out)?;
        }
        (Tuple(xs), Tuple(ys)) if xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys.iter()) {
                expand(d, mode, x, y, slots, out)?;
            }
        }
        // §4.3. A written anonymous record can hide fields of the
        // supplied value. The source solver checks invariant centers;
        // neither joining literals nor nominal layout uses this view.
        (Record(None, xs), Record(None, ys))
            if matches!(mode, Completion::Annotated) && xs.len() > ys.len() =>
        {
            let mut target = ys.iter().peekable();
            for (key, x) in xs.iter() {
                if let Some((name, y)) = target.peek()
                    && key == name
                {
                    expand(d, mode, x, y, slots, out)?;
                    target.next();
                } else {
                    for _ in 0..x.width() {
                        slots.next()?;
                    }
                }
            }
            target.next().is_none().then_some(())?;
        }
        (Record(a, xs), Record(b, ys)) if a == b && xs.len() == ys.len() => {
            for ((k, x), (l, y)) in xs.iter().zip(ys.iter()) {
                (k == l).then_some(())?;
                expand(d, mode, x, y, slots, out)?;
            }
        }
        _ => return None,
    }
    Some(())
}

impl Columns {
    pub(in super::super::super) fn complete(
        &mut self,
        d: &mut Driver<'_>,
        target: &RowShape,
    ) -> Option<()> {
        self.complete_with(d, target, Completion::Literal)
    }

    pub(super) fn complete_with(
        &mut self,
        d: &mut Driver<'_>,
        target: &RowShape,
        mode: Completion,
    ) -> Option<()> {
        if self.shape == *target {
            return Some(());
        }
        let mut out = Vec::with_capacity(target.width());
        expand(
            d,
            mode,
            &self.shape,
            target,
            &mut self.iter().copied(),
            &mut out,
        )?;
        self.slots = out.into();
        self.shape = target.clone();
        Some(())
    }

    pub(in super::super::super) fn align(
        d: &mut Driver<'_>,
        a: &mut Self,
        b: &mut Self,
    ) -> Option<()> {
        let target = combine(&a.shape, &b.shape)?;
        a.complete(d, &target)?;
        b.complete(d, &target)
    }
}

fn complete_row(d: &mut Driver<'_>, tree: &RowShape, value: &mut Data) -> Option<()> {
    match (tree, &mut *value) {
        // combine treats a leaf as a candidate empty column. A scalar
        // value cannot acquire a structural layout. Leave these rows
        // in item storage. Nominal layouts still require their own
        // checked conversions unless a solved any accepted the literal.
        (
            RowShape::Tuple(_) | RowShape::Record(None, _) | RowShape::List(_) | RowShape::Unit,
            Data::Scalar(..) | Data::Inferred(..) | Data::Pending(_) | Data::Never(_),
        ) => return None,
        (RowShape::List(child), Data::Sequence(i)) if **child != RowShape::Leaf => {
            d.general_empty(*i).then_some(())?;
            *value = d.empty_columns((**child).clone());
        }
        (RowShape::List(child), Data::Columns(cols)) => cols.complete(d, child)?,
        (RowShape::Tuple(fields), Data::Tuple(xs)) => {
            for (field, x) in fields.iter().zip(Rc::make_mut(xs)) {
                complete_row(d, field, x)?;
            }
        }
        (RowShape::Record(_, fields), Data::Record(_, xs)) => {
            let xs = Rc::make_mut(xs);
            for (name, field) in fields.iter() {
                complete_row(d, field, xs.get_mut(name)?)?;
            }
        }
        _ => (),
    }
    Some(())
}

// Only reached when a row differs from the first row. Avoid inspecting
// each item twice in the usual homogeneous case.
pub(super) fn complete_rows(
    d: &mut Driver<'_>,
    values: &mut [Data],
    mut tree: RowShape,
    site: &Node,
) -> Option<RowShape> {
    for row in &values[1..] {
        tree = combine(&tree, &super::shape(d, row, site)?)?;
    }
    for row in values {
        complete_row(d, &tree, row)?;
    }
    Some(tree)
}
