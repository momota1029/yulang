//! Empty sublists have no values from which to recover a row shape.
//! A row length, zero or otherwise, is data and must survive a change
//! of payload representation.
use super::*;

#[cfg(test)]
mod packets;
#[cfg(test)]
mod steps;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super::super) enum Completion {
    Literal,
    Annotated,
}

impl Completion {
    pub(in super::super) fn accepts(self, d: &Driver<'_>, i: usize) -> bool {
        match self {
            Self::Literal => d.general_empty(i),
            // A written type fixes the shared center (§4.7). Its empty
            // view can be built without changing the original writer.
            Self::Annotated => d.unpinned_empty(i),
        }
    }
}

// Find a candidate layout, then check each differing leaf against its
// writer. A scalar already containing values is never a wildcard.
pub(super) fn combine(left: &RowShape, right: &RowShape) -> Option<RowShape> {
    together(left, right, Uses::Alternatives)
}

impl RowShape {
    // Two reads of one empty row need all requested fields. In
    // contrast, a key supplied by only one of two alternative values
    // needs a presence column.
    pub(in super::super::super) fn for_reads(&self, other: &Self) -> Option<Self> {
        together(self, other, Uses::Simultaneous)
    }
}

#[derive(Clone, Copy)]
enum Uses {
    Alternatives,
    Simultaneous,
}

fn together(left: &RowShape, right: &RowShape, uses: Uses) -> Option<RowShape> {
    let combine = |a: &RowShape, b: &RowShape| together(a, b, uses);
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
        (Record(None, xs), Record(None, ys)) => Record(None, record_union(xs, ys, uses)?),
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

// Anonymous fields are sorted. This combines storage only. Keep every
// key and consult the declared view separately at the type boundary.
fn record_union(
    left: &[(String, RowShape)],
    right: &[(String, RowShape)],
    uses: Uses,
) -> Option<Rc<[(String, RowShape)]>> {
    use RowShape::OptionalField;
    let combine = |a: &RowShape, b: &RowShape| together(a, b, uses);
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
                _ if matches!(uses, Uses::Simultaneous) => field.clone(),
                OptionalField(_) => field.clone(),
                _ => OptionalField(Rc::new(field.clone())),
            },
        ));
    }
    Some(fields.into())
}

// A sampled constructor must pass the same per-column checks without
// reading an inactive register or building its replacement columns.
enum Expansion<'a> {
    Check,
    Build(&'a mut Vec<usize>),
}

impl Expansion<'_> {
    fn push(&mut self, slot: usize) {
        if let Self::Build(slots) = self {
            slots.push(slot);
        }
    }

    fn empty(&mut self, d: &mut Driver<'_>, tree: &RowShape) {
        if let Self::Build(slots) = self {
            slots.extend(
                (0..tree.width()).map(|_| d.emit_list(ListOp::Pack(Vec::new()), center(&[]))),
            );
        }
    }

    fn presence(&mut self, d: &mut Driver<'_>, source: usize, present: bool) {
        if let Self::Build(slots) = self {
            slots.push(d.emit_list(
                ListOp::FieldPresence { source, present },
                Expr::Literal(Value::Num(0.into())),
            ));
        }
    }
}

fn expand(
    d: &mut Driver<'_>,
    mode: Completion,
    source: &RowShape,
    target: &RowShape,
    slots: &mut (impl Iterator<Item = usize> + Clone),
    out: &mut Expansion<'_>,
) -> Option<()> {
    use RowShape::*;
    match (source, target) {
        (Leaf, Leaf) | (Unit, Unit) | (Char, Char) => out.push(slots.next()?),
        (Record(a, xs), Record(b, ys)) if a == b && xs.is_empty() && ys.is_empty() => {
            out.push(slots.next()?);
        }
        (Bytes, Bytes) | (Path, Path) => {
            out.push(slots.next()?);
            out.push(slots.next()?);
        }
        (Leaf, _) if mode.accepts(d, slots.next()?) => out.empty(d, target),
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
                out.presence(d, parent, false);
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
                    out.presence(d, parent, x.is_some());
                    if let Some(x) = x {
                        expand(d, mode, x, payload, slots, out)?;
                    } else {
                        out.empty(d, payload);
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
    // A fold may already have concrete columns for some positions.
    // Check every proposed change before emitting even one empty pack.
    pub(in super::super::super) fn complete_for_reads(
        &mut self,
        d: &mut Driver<'_>,
        reads: &RowShape,
    ) -> Option<()> {
        let target = self.shape.for_reads(reads)?;
        if target == self.shape {
            return Some(());
        }
        expand(
            d,
            Completion::Literal,
            &self.shape,
            &target,
            &mut self.iter().copied(),
            &mut Expansion::Check,
        )?;
        self.complete(d, &target)
    }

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
        let mut slots = Vec::with_capacity(target.width());
        expand(
            d,
            mode,
            &self.shape,
            target,
            &mut self.iter().copied(),
            &mut Expansion::Build(&mut slots),
        )?;
        self.slots = slots.into();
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
    site: &Node,
) -> Option<()> {
    complete_value(d, tree, value, mode, site, false)
}

// PacketLayouts.check_iff. A loop packet reuses its slots across
// iterations without running the column encoder. A merged option
// layout can replace an empty payload, never an occupied scalar.
// Validate it without emitting steps or reading inactive registers.
pub(in super::super::super) fn packet_shape(
    d: &mut Driver<'_>,
    value: &Data,
    site: &Node,
) -> Option<RowShape> {
    fn merged_payload(tree: &RowShape) -> bool {
        match tree {
            RowShape::Opt(child) => **child != RowShape::Leaf,
            RowShape::Tuple(fields) => fields.iter().any(merged_payload),
            RowShape::Record(_, fields) => fields.iter().any(|(_, t)| merged_payload(t)),
            _ => false,
        }
    }
    let tree = super::layout_of(d, value, site, super::LayoutUse::Packet)?;
    let accepted = !merged_payload(&tree)
        || complete_value(
            d,
            &tree,
            &mut value.clone(),
            Completion::Literal,
            site,
            true,
        )
        .is_some();
    #[cfg(test)]
    packets::observe(d, value, site, accepted.then_some(&tree));
    accepted.then_some(tree)
}

// A stored constructor can have several possible payloads. Check all
// sampled values without emitting any list operations. Only the live
// arm can actually be packed when optional::encode dispatches it.
fn complete_value(
    d: &mut Driver<'_>,
    tree: &RowShape,
    value: &mut Data,
    mode: Completion,
    site: &Node,
    sample: bool,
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
            if !sample {
                *value = d.empty_columns((**child).clone());
            }
        }
        (RowShape::List(child), Data::Columns(cols)) if **child != cols.shape => {
            if sample {
                expand(
                    d,
                    mode,
                    &cols.shape,
                    child,
                    &mut cols.iter().copied(),
                    &mut Expansion::Check,
                )?;
            } else {
                cols.complete_with(d, child, mode)?;
            }
        }
        (RowShape::Opt(child), Data::Variant(..)) if **child != RowShape::Leaf => {
            for mut arm in d.choice_samples(value, site).ok()? {
                let Data::Symbol(..) = arm else {
                    return None;
                };
                complete_value(d, tree, &mut arm, mode, site, true)?;
            }
        }
        // A missing option can borrow any payload layout. A just
        // contributes its own value, including a nonempty scalar.
        (RowShape::Opt(child), Data::Symbol(Tag::Enum(k), Some(payload)))
            if d.lib.option_tags().is_some_and(|[just, _]| just == *k) =>
        {
            complete_value(d, child, Rc::make_mut(payload), mode, site, sample)?;
        }
        (RowShape::Tuple(fields), Data::Tuple(xs)) => {
            for (field, x) in fields.iter().zip(Rc::make_mut(xs)) {
                complete_value(d, field, x, mode, site, sample)?;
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
                        complete_value(d, child, value, mode, site, sample)?;
                    }
                } else {
                    complete_value(d, field, xs.get_mut(name)?, mode, site, sample)?;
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
        complete_row(d, &tree, row, Completion::Literal, site)?;
    }
    Some(tree)
}
