//! Empty sublists have no values from which to recover a row shape.
//! A row length, zero or otherwise, is data and must survive a change
//! of payload representation.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super::super) enum Completion {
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
        (OptionalField(a), OptionalField(b)) => OptionalField(Rc::new(combine(a, b)?)),
        (Tuple(a), Tuple(b)) if a.len() == b.len() => Tuple(
            a.iter()
                .zip(b.iter())
                .map(|(a, b)| combine(a, b))
                .collect::<Option<_>>()?,
        ),
        (Record(None, xs), Record(None, ys)) => Record(None, record_union(xs, ys)?),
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

// Anonymous fields are sorted. A key seen on just one side needs a
// presence column, including when a later row supplies it again. This
// combines storage only. Keep every key and consult the declared view
// separately at the type boundary.
fn record_union(
    left: &[(String, RowShape)],
    right: &[(String, RowShape)],
) -> Option<Rc<[(String, RowShape)]>> {
    use RowShape::OptionalField;
    let mut fields = Vec::with_capacity(left.len().max(right.len()));
    let mut a = left.iter().peekable();
    let mut b = right.iter().peekable();
    while a.peek().is_some() || b.peek().is_some() {
        let (name, field) = match (a.peek(), b.peek()) {
            (Some((x, _)), Some((y, _))) if x == y => {
                let (key, s) = a.next()?;
                let (_, t) = b.next()?;
                let child = match (s, t) {
                    (OptionalField(x), OptionalField(y)) => OptionalField(Rc::new(combine(x, y)?)),
                    (OptionalField(x), y) | (y, OptionalField(x)) => {
                        OptionalField(Rc::new(combine(x, y)?))
                    }
                    _ => combine(s, t)?,
                };
                fields.push((key.clone(), child));
                continue;
            }
            (Some((x, _)), Some((y, _))) if x < y => a.next()?,
            (Some(_), None) => a.next()?,
            _ => b.next()?,
        };
        fields.push((
            name.clone(),
            match field {
                OptionalField(_) => field.clone(),
                _ => OptionalField(Rc::new(field.clone())),
            },
        ));
    }
    Some(fields.into())
}

fn expand(
    d: &mut Driver<'_>,
    mode: Completion,
    source: &RowShape,
    target: &RowShape,
    slots: &mut (impl Iterator<Item = usize> + Clone),
    out: &mut Vec<usize>,
) -> Option<()> {
    use RowShape::*;
    match (source, target) {
        (Leaf, Leaf) | (Unit, Unit) | (Char, Char) => out.push(slots.next()?),
        (Record(a, xs), Record(b, ys)) if a == b && xs.is_empty() && ys.is_empty() => {
            out.push(slots.next()?);
        }
        (Bytes, Bytes) | (Path, Path) => out.extend([slots.next()?, slots.next()?]),
        (Leaf, _) if mode.accepts(d, slots.next()?) => {
            out.extend(
                (0..target.width()).map(|_| d.emit_list(ListOp::Pack(Vec::new()), center(&[]))),
            );
        }
        (List(x), List(y)) | (Opt(x), Opt(y)) | (OptionalField(x), OptionalField(y)) => {
            out.push(slots.next()?);
            expand(d, mode, x, y, slots, out)?;
        }
        (Tuple(xs), Tuple(ys)) if xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys.iter()) {
                expand(d, mode, x, y, slots, out)?;
            }
        }
        // §4.3. An anonymous annotation can hide keys and request
        // optional keys. The source solver still checks both invariant
        // element bounds. All parent columns have the same row count.
        (Record(None, xs), Record(None, ys))
            if matches!(mode, Completion::Annotated)
                || ys
                    .iter()
                    .any(|(_, field)| matches!(field, OptionalField(_))) =>
        {
            let parent = slots.clone().next()?;
            if xs.is_empty() {
                slots.next()?;
            }
            if ys.is_empty() {
                out.push(d.emit_list(
                    ListOp::FieldPresence {
                        source: parent,
                        present: false,
                    },
                    Expr::Literal(Value::Num(0.into())),
                ));
            }
            let mut source = xs.iter().peekable();
            for (name, y) in ys.iter() {
                while source.peek().is_some_and(|(key, _)| key < name) {
                    if mode == Completion::Literal {
                        return None;
                    }
                    let (_, extra) = source.next()?;
                    slots.nth(extra.width().checked_sub(1)?)?;
                }
                let x = source.next_if(|(key, _)| key == name).map(|(_, x)| x);
                if let OptionalField(payload) = y
                    && !matches!(x, Some(OptionalField(_)))
                {
                    let present = x.is_some();
                    out.push(d.emit_list(
                        ListOp::FieldPresence {
                            source: parent,
                            present,
                        },
                        Expr::Literal(Value::Num(0.into())),
                    ));
                    if let Some(x) = x {
                        expand(d, mode, x, payload, slots, out)?;
                    } else {
                        out.extend(
                            (0..payload.width())
                                .map(|_| d.emit_list(ListOp::Pack(Vec::new()), center(&[]))),
                        );
                    }
                } else {
                    expand(d, mode, x?, y, slots, out)?;
                }
            }
            if mode == Completion::Literal && source.peek().is_some() {
                return None;
            }
            for (_, extra) in source {
                slots.nth(extra.width().checked_sub(1)?)?;
            }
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
        branch: Option<usize>,
    ) -> Option<()> {
        let target = combine(&a.shape, &b.shape)?;
        let Some(branch) = branch.filter(|_| has_optional_field(&target)) else {
            a.complete(d, &target)?;
            return b.complete(d, &target);
        };
        // FieldPresence reads a parent length. Only the selected
        // arm has populated that register. Reuse the saved test
        // when constructing its presence and payload columns.
        let Step::Unless { test, .. } = d.steps[branch] else {
            unreachable!()
        };
        let gate = d.steps.len();
        d.steps.push(Step::Unless {
            test,
            target: usize::MAX,
        });
        let left = a.complete(d, &target);
        let done = d.steps.len();
        d.steps.push(Step::Jump(usize::MAX));
        d.patch(gate);
        let right = b.complete(d, &target);
        d.patch(done);
        left.and(right)
    }
}

pub(super) fn complete_row(
    d: &mut Driver<'_>,
    tree: &RowShape,
    value: &mut Data,
    mode: Completion,
) -> Option<()> {
    match (tree, &mut *value) {
        // §6.5. Construction casts have already run. Only an empty
        // column can acquire a layout here. A scalar beside a non-leaf
        // remains a member of the union, regardless of literal order.
        (_, Data::Scalar(..) | Data::Inferred(..) | Data::Pending(_) | Data::Never(_))
            if *tree != RowShape::Leaf =>
        {
            return None;
        }
        (RowShape::List(child), Data::Sequence(i)) if **child != RowShape::Leaf => {
            d.general_empty(*i).then_some(())?;
            *value = d.empty_columns((**child).clone());
        }
        (RowShape::List(child), Data::Columns(cols)) => cols.complete_with(d, child, mode)?,
        (RowShape::Tuple(fields), Data::Tuple(xs)) => {
            for (field, x) in fields.iter().zip(Rc::make_mut(xs)) {
                complete_row(d, field, x, mode)?;
            }
        }
        (RowShape::Record(_, fields), Data::Record(_, xs)) => {
            let xs = Rc::make_mut(xs);
            for (name, field) in fields.iter() {
                if let RowShape::OptionalField(child) = field {
                    // Validate a present item before committing to the
                    // shared column layout. A guarded payload can only
                    // be touched inside its presence gate.
                    if let Some(value) = xs.get_mut(name)
                        && !matches!(value, Data::Optional(_))
                    {
                        complete_row(d, child, value, mode)?;
                    }
                } else {
                    complete_row(d, field, xs.get_mut(name)?, mode)?;
                }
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
        complete_row(d, &tree, row, Completion::Literal)?;
    }
    Some(tree)
}
