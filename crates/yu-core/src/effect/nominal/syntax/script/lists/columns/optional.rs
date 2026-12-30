//! Each opt contributes a length and at most one payload. The
//! nominal tag remains part of the shape, so opt (list a) differs
//! from list (list a). See NestedColumns.optional_read and optional_fold.
use super::*;

pub(super) fn shape(
    d: &Driver<'_>,
    value: &Data,
    site: &Node,
    usage: LayoutUse,
) -> Option<RowShape> {
    let [just, nil] = d.lib.option_tags()?;
    if let Data::Symbol(Tag::Enum(k), payload) = value {
        let child = match payload {
            None if *k == nil => RowShape::Leaf,
            Some(v) if *k == just => super::layout_of(d, v, site, usage)?,
            _ => return None,
        };
        return Some(RowShape::Opt(Rc::new(child)));
    }
    if !d.all_tags(
        value,
        |tag| matches!(tag,Tag::Enum(k) if k.owner == just.owner),
    ) {
        return None;
    }
    // A missing value contributes no constraint on the payload layout.
    let mut child = RowShape::Leaf;
    for arm in d.choice_samples(value, site).ok()? {
        match arm {
            Data::Symbol(Tag::Enum(k), None) if k == nil => (),
            Data::Symbol(Tag::Enum(k), Some(v)) if k == just => {
                child = empty::combine(&child, &super::layout_of(d, &v, site, usage)?)?;
            }
            _ => return None,
        }
    }
    Some(RowShape::Opt(Rc::new(child)))
}

// Pack only after all rows have supplied their layouts. In a dynamic
// choice only the selected arm has an initialized payload.
pub(super) fn encode(
    d: &mut Driver<'_>,
    tree: &RowShape,
    value: &mut Data,
    site: &Node,
) -> Check<()> {
    match (tree, &mut *value) {
        (RowShape::Opt(child), _) => {
            *value = match value {
                Data::Variant(i, origin) => {
                    d.dispatch_variant(*i, origin.clone(), site, |d, arm| {
                        encode_arm(d, child, arm, site)
                    })?
                }
                _ => encode_arm(d, child, value.clone(), site)?,
            };
        }
        (RowShape::List(child), Data::List(items))
            if items.owner().is_none() && has_record_view(child) =>
        {
            *value = Data::Columns(d.pack_as(child, &mut items.to_vec(), site)?);
        }
        (RowShape::Tuple(fields), Data::Tuple(items)) => {
            for (field, item) in fields.iter().zip(Rc::make_mut(items)) {
                encode(d, field, item, site)?;
            }
        }
        (RowShape::Record(owner, fields), Data::Record(_, items)) => {
            let items = Rc::make_mut(items);
            if owner.is_none() {
                // All expressions have already run. As in an annotated
                // column view, publish only the declared keys.
                items.retain(|key, _| fields.binary_search_by(|(name, _)| name.cmp(key)).is_ok());
            }
            for (key, field) in fields.iter() {
                if let RowShape::OptionalField(child) = field {
                    let column = encode_field(d, child, items.get(key).cloned(), site)?;
                    items.insert(key.clone(), column);
                } else {
                    let item = items.get_mut(key).ok_or_else(|| mismatch(site))?;
                    encode(d, field, item, site)?;
                }
            }
        }
        _ => (),
    }
    Ok(())
}

fn encode_arm(d: &mut Driver<'_>, child: &RowShape, arm: Data, site: &Node) -> Check<Data> {
    let [just, nil] = d.lib.option_tags().ok_or_else(|| unsupported(site))?;
    match arm {
        Data::Symbol(Tag::Enum(k), None) if k == nil => {
            if *child == RowShape::Leaf {
                d.literal_part(Vec::new(), site)
            } else {
                Ok(d.empty_columns(child.clone()))
            }
        }
        Data::Symbol(Tag::Enum(k), Some(v)) if k == just => {
            // NestedColumns.optional_view_replace. Project an already
            // evaluated payload against its stored record layout, just
            // as for a present record field. nil owns no payload.
            if has_record_view(child) {
                return d
                    .pack_as(child, &mut [Rc::unwrap_or_clone(v)], site)
                    .map(Data::Columns);
            }
            // The shape pass checked samples without emitting any
            // columns. Complete the live payload before wrapping it
            // in a singleton makes an empty child into a packed run.
            let mut value = Rc::unwrap_or_clone(v);
            empty::complete_row(d, child, &mut value, empty::Completion::Literal, site)
                .ok_or_else(|| mismatch(site))?;
            let mut row = d.literal_part(vec![value], site)?;
            match &mut row {
                Data::Sequence(_) if *child == RowShape::Leaf => (),
                Data::Columns(cols) => cols.complete(d, child).ok_or_else(|| mismatch(site))?,
                _ => return Err(mismatch(site)),
            }
            Ok(row)
        }
        _ => Err(mismatch(site)),
    }
}

// A record can omit a key entirely or carry a guarded field after a
// branch join. As in field_or, the absent path owns no readable value.
fn encode_field(
    d: &mut Driver<'_>,
    child: &RowShape,
    value: Option<Data>,
    site: &Node,
) -> Check<Data> {
    let empty = |d: &mut Driver<'_>| {
        if *child == RowShape::Leaf {
            d.literal_part(Vec::new(), site)
        } else {
            Ok(d.empty_columns(child.clone()))
        }
    };
    let one = |d: &mut Driver<'_>, item: Data| {
        if *child == RowShape::Leaf {
            match d.literal_part(vec![item], site)? {
                row @ Data::Sequence(_) => Ok(row),
                _ => Err(mismatch(site)),
            }
        } else {
            d.pack_as(child, &mut [item], site).map(Data::Columns)
        }
    };
    let Some(value) = value else { return empty(d) };
    let Data::Optional(pair) = value else {
        return one(d, value);
    };
    match pair.0 {
        Data::Scalar(_, Expr::Literal(Value::Bit(false))) => empty(d),
        Data::Scalar(_, Expr::Literal(Value::Bit(true))) => one(d, pair.1.clone()),
        _ => {
            let gate = d.unless(pair.0.clone(), site)?;
            let present = one(d, pair.1.clone())?;
            let skip = d.steps.len();
            d.steps.push(Step::Jump(usize::MAX));
            d.patch(gate);
            let absent = empty(d)?;
            d.patch(skip);
            d.merge(gate, present, absent, site)
        }
    }
}

pub(super) fn decode_field(d: &mut Driver<'_>, row: Data, site: &Node) -> Check<Data> {
    let (_, present, item) = read(d, row, site)?;
    Ok(Data::optional(present, item))
}

// The window is already checked against its parent. Do not emit an
// unconditional read of item zero: nil owns no child cell.
pub(super) fn decode(d: &mut Driver<'_>, row: Data, site: &Node) -> Check<Data> {
    let [just, nil] = d.lib.option_tags().ok_or_else(|| unsupported(site))?;
    // An all-missing column has no witness for the argument layout.
    // In particular, never invent a scalar just to lower a dead arm
    // that expects a nested list or a record.
    if d.known_empty(source(&row, site)?) {
        return Ok(Data::Symbol(Tag::Enum(nil), None));
    }
    let (branch, _, item) = read(d, row, site)?;
    d.merge(
        branch,
        Tag::Enum(just).build(item),
        Data::Symbol(Tag::Enum(nil), None),
        site,
    )
}

fn source(row: &Data, site: &Node) -> Check<usize> {
    match row {
        Data::Sequence(i) => Ok(*i),
        Data::Columns(cols) => Ok(cols[0]),
        _ => Err(mismatch(site)),
    }
}

fn read(d: &mut Driver<'_>, row: Data, site: &Node) -> Check<(usize, Data, Data)> {
    let first = source(&row, site)?;
    let zero = Expr::Literal(Value::Num(0.into()));
    let present = Expr::Binary(
        Op::Greater,
        Box::new(d.list_length(first)),
        Box::new(zero.clone()),
    );
    // The flag may travel in a captured record. Keep the checked bit
    // in its own slot alongside the payload, including on the absent arm.
    let present = Data::Scalar(Base::Bool, Expr::Read(d.slot(present) + 1));
    let branch = d.unless(present.clone(), site)?;
    let item = match row {
        Data::Sequence(i) => d.list_index(i, zero),
        Data::Columns(cols) => {
            let key = d.slot(zero);
            cols.read(d, key, false, site)?
        }
        _ => return Err(mismatch(site)),
    };
    d.patch(branch);
    Ok((branch, present, item))
}
