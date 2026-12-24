//! Each opt contributes a length and at most one payload. The
//! nominal tag remains part of the shape, so opt (list a) differs
//! from list (list a). See NestedColumns.optional_read and optional_fold.
use super::*;

pub(super) fn shape(d: &Driver<'_>, value: &Data, site: &Node) -> Option<RowShape> {
    let [just, nil] = d.lib.option_tags()?;
    if let Data::Symbol(Tag::Enum(k), payload) = value {
        let child = match payload {
            None if *k == nil => RowShape::Leaf,
            Some(v) if *k == just => super::shape(d, v, site)?,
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
                child = empty::combine(&child, &super::shape(d, &v, site)?)?;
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
        (RowShape::Tuple(fields), Data::Tuple(items)) => {
            for (field, item) in fields.iter().zip(Rc::make_mut(items)) {
                encode(d, field, item, site)?;
            }
        }
        (RowShape::Record(_, fields), Data::Record(_, items)) => {
            let items = Rc::make_mut(items);
            for (key, field) in fields.iter() {
                let item = items.get_mut(key).ok_or_else(|| mismatch(site))?;
                encode(d, field, item, site)?;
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
            let mut row = d.literal_part(vec![Rc::unwrap_or_clone(v)], site)?;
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

// The window is already checked against its parent. Do not emit an
// unconditional read of item zero: nil owns no child cell.
pub(super) fn decode(d: &mut Driver<'_>, row: Data, site: &Node) -> Check<Data> {
    let [just, nil] = d.lib.option_tags().ok_or_else(|| unsupported(site))?;
    let first = match &row {
        Data::Sequence(i) => *i,
        Data::Columns(cols) => cols[0],
        _ => return Err(mismatch(site)),
    };
    // An all-missing column has no witness for the argument layout.
    // In particular, never invent a scalar just to lower a dead arm
    // that expects a nested list or a record.
    if d.known_empty(first) {
        return Ok(Data::Symbol(Tag::Enum(nil), None));
    }
    let zero = Expr::Literal(Value::Num(0.into()));
    let present = Expr::Binary(
        Op::Greater,
        Box::new(d.list_length(first)),
        Box::new(zero.clone()),
    );
    let branch = d.unless(Data::Scalar(Base::Bool, present), site)?;
    let item = match row {
        Data::Sequence(i) => d.list_index(i, zero),
        Data::Columns(cols) => {
            let key = d.slot(zero);
            cols.read(d, key, false, site)?
        }
        _ => return Err(mismatch(site)),
    };
    d.patch(branch);
    d.merge(
        branch,
        Tag::Enum(just).build(item),
        Data::Symbol(Tag::Enum(nil), None),
        site,
    )
}
