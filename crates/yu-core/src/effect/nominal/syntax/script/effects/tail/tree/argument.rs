//! The type parameter of a family can itself be a finite product. Keep
//! a shape per parameter, never an example value or a branch's registers.
//! Subsequent occurrences must have the same owner, labels and arity.
use super::payload::Field;
use super::*;

pub(super) struct Inputs {
    pub(super) arguments: Vec<Argument>,
    pub(super) callbacks: Vec<usize>,
}

impl Argument {
    fn tree_shape(
        d: &Driver<'_>,
        x: &Data,
        depth: usize,
        budget: &mut usize,
        site: &Node,
    ) -> Check<Self> {
        if *budget == 0 || depth > PRODUCT_DEPTH {
            return Err(unsupported(site));
        }
        *budget -= 1;
        Ok(match x {
            Data::Symbol(..) | Data::Variant(..) => {
                lists::row_shape(d, x, site).ok_or_else(|| unsupported(site))?
            }
            Data::Sequence(_) => Self::List(Rc::new(Self::Leaf)),
            Data::Columns(cols) => Self::List(Rc::new(cols.shape.clone())),
            Data::Tuple(xs) if xs.is_empty() => Self::Unit,
            Data::Tuple(xs) => Self::Tuple(
                xs.iter()
                    .map(|v| Self::tree_shape(d, v, depth + 1, budget, site))
                    .collect::<Check<_>>()?,
            ),
            Data::Record(name, fields) => {
                let mut entries: Vec<_> = fields.iter().collect();
                entries.sort_unstable_by_key(|(key, _)| *key);
                Self::Record(
                    name.clone(),
                    entries
                        .into_iter()
                        .map(|(k, v)| {
                            Ok((k.clone(), Self::tree_shape(d, v, depth + 1, budget, site)?))
                        })
                        .collect::<Check<_>>()?,
                )
            }
            _ => Self::Leaf,
        })
    }

    pub(super) fn tree_template(
        &self,
        d: &mut Driver<'_>,
        source: &mut Option<usize>,
        choices: &mut Vec<(usize, Rc<Self>)>,
    ) -> Data {
        match self {
            Self::Opt(item) => {
                // Keep only the handle in the containing node. Allocate
                // the child recipes once the whole node is contiguous.
                let slot = d.opaque(Kind::Closure);
                choices.push((slot, item.clone()));
                if let Some(i) = source {
                    *i += 1;
                }
                Data::Variant(slot, None)
            }
            Self::OptionalField(child) => Data::optional(
                Self::Leaf.tree_template(d, source, choices),
                child.tree_template(d, source, choices),
            ),
            Self::Unit => Data::unit(),
            Self::Leaf | Self::List(_) | Self::Bytes | Self::Path | Self::Char => {
                let mut allocate = || {
                    if let Some(first) = source {
                        let slot = d.pending_transfer(*first, lists::center(&[]));
                        d.weak.ties.push((*first, slot));
                        *first += 1;
                        slot
                    } else {
                        d.pending(lists::center(&[]))
                    }
                };
                if *self == Self::Char {
                    return text::character(Data::Pending(allocate()));
                }
                if matches!(self, Self::Bytes | Self::Path) {
                    // A single reconstructed value owns one octet list.
                    // Only rows of such values need the length column.
                    let slot = allocate();
                    d.list_input(Data::Pending(slot));
                    return if *self == Self::Path {
                        effects::path(slot)
                    } else {
                        effects::bytes(slot)
                    };
                }
                let Self::List(row) = self else {
                    return Data::Pending(allocate());
                };
                let slots: Rc<[_]> = (0..row.width()).map(|_| allocate()).collect();
                for &i in slots.iter() {
                    d.list_input(Data::Pending(i));
                }
                if **row == Self::Leaf {
                    Data::Sequence(slots[0])
                } else {
                    Data::Columns(lists::Columns {
                        shape: (**row).clone(),
                        slots,
                    })
                }
            }
            Self::Tuple(fields) => Data::Tuple(
                fields
                    .iter()
                    .map(|f| f.tree_template(d, source, choices))
                    .collect(),
            ),
            Self::Record(name, fields) => Data::Record(
                name.clone(),
                Rc::new(
                    fields
                        .iter()
                        .map(|(k, f)| (k.clone(), f.tree_template(d, source, choices)))
                        .collect(),
                ),
            ),
        }
    }

    pub(super) fn tree_options(
        d: &mut Driver<'_>,
        mut choices: Vec<(usize, Rc<Self>)>,
        site: &Node,
    ) -> Check<()> {
        while let Some((slot, item)) = choices.pop() {
            let [just, nil] = d.lib.option_tags().ok_or_else(|| unsupported(site))?;
            let child = item.tree_template(d, &mut None, &mut choices);
            let mut alternatives = Vec::new();
            for mut body in [
                Tag::Enum(just).build(child),
                Data::Symbol(Tag::Enum(nil), None),
            ] {
                let layout = Driver::capture_layout(&mut body, site)?;
                alternatives.push(escape::Alternative {
                    tag: d.steps.len(),
                    other: Vec::new(),
                    body,
                });
                d.emit_control(Control::Closing(Closing::Recipe { layout }));
            }
            d.effects.closures.insert(slot, alternatives.into());
        }
        Ok(())
    }

    pub(super) fn tree_visit(
        &self,
        x: &Data,
        site: &Node,
        cell: &mut impl FnMut(&Data, bool) -> Check<()>,
    ) -> Check<()> {
        match (self, x) {
            (Self::Leaf, x) => cell(x, false)?,
            (Self::Opt(_), x) => cell(x, true)?,
            (Self::OptionalField(child), Data::Optional(pair)) => {
                cell(&pair.0, false)?;
                child.tree_visit(&pair.1, site, cell)?;
            }
            (Self::Unit, Data::Tuple(xs)) if xs.is_empty() => (),
            (Self::List(row), Data::Sequence(_) | Data::Pending(_)) if **row == Self::Leaf => {
                cell(x, false)?
            }
            (Self::List(row), Data::Columns(cols)) if **row == cols.shape => {
                for &i in cols.iter() {
                    cell(&Data::Sequence(i), false)?;
                }
            }
            (Self::Tuple(fields), Data::Tuple(xs)) if fields.len() == xs.len() => {
                for (field, x) in fields.iter().zip(xs.iter()) {
                    field.tree_visit(x, site, cell)?;
                }
            }
            (Self::Record(name, fields), Data::Record(other, xs))
                if name == other && fields.len() == xs.len() =>
            {
                for (k, field) in fields.iter() {
                    field.tree_visit(xs.get(k).ok_or_else(|| mismatch(site))?, site, cell)?;
                }
            }
            _ => return Err(mismatch(site)),
        }
        Ok(())
    }

    // Shape discovery never executes a branch. Follow only positions
    // resolved as recursive by the declaration, and never unfold a
    // recursive recipe. Shared inputs are visited at most once.
    pub(super) fn tree_arguments(
        d: &Driver<'_>,
        owner: TreeFamily,
        fields: &[Payload],
        value: Option<&Data>,
        hint: Option<rows::TreePort<'_>>,
        site: &Node,
    ) -> Check<Inputs> {
        let mut callbacks = Vec::new();
        let mut args: Vec<_> = (0..d.tree_arity(owner)).map(|_| None).collect();
        let mut left = args.len();
        if let Some(value) = value
            && left != 0
        {
            let mut budget = PRODUCT_LIMIT;
            let mut seen = std::collections::HashSet::new();
            let mut work = vec![value];
            while let Some(v) = work.pop() {
                if left == 0 {
                    break;
                }
                if !seen.insert(std::ptr::from_ref(v)) {
                    continue;
                }
                let (tag, arg) = match v {
                    Data::List(xs) => {
                        if let Some(entry) = xs.entry {
                            work.extend(
                                xs.iter()
                                    .rev()
                                    .filter_map(|v| entry.split(v).map(|pair| pair.1)),
                            );
                        } else {
                            work.extend(xs.iter().rev());
                        }
                        continue;
                    }
                    Data::Variant(i, _) => {
                        if let Some(bodies) = d.effects.closure_bodies(*i) {
                            work.extend(bodies);
                        }
                        continue;
                    }
                    Data::Symbol(Tag::Enum(key), x) if owner == TreeFamily::Enum(key.owner) => {
                        (key.tag, x.as_deref())
                    }
                    Data::Record(Some(_), _)
                        if d.tree_record_id(v).map(TreeFamily::Struct) == Some(owner) =>
                    {
                        (0, Some(v))
                    }
                    Data::Symbol(Tag::Enum(key), Some(v))
                        if d.lib.option_tags().is_some_and(|[just, _]| *key == just) =>
                    {
                        work.push(v);
                        continue;
                    }
                    _ => continue,
                };
                let payload = &fields[tag];
                if matches!(payload, Payload::Function) {
                    continue;
                }
                payload.visit(arg, site, |field, x| {
                    match field {
                        Field::Parameter(i) if args[i].is_none() => {
                            if x.callable() {
                                callbacks.push(i);
                            }
                            args[i] = Some(Self::tree_shape(d, x, 0, &mut budget, site)?);
                            left -= 1;
                        }
                        Field::Child | Field::Children(_) | Field::Optional => work.push(x),
                        _ => {}
                    }
                    Ok(())
                })?;
            }
        }
        let mut budget = PRODUCT_LIMIT;
        if left != 0
            && let Some(port) = hint
            && let Some(types) = port.arguments(owner, &mut budget, PRODUCT_DEPTH)
            && types.len() == args.len()
        {
            for (arg, ty) in args.iter_mut().zip(types) {
                arg.get_or_insert(ty);
            }
        }
        Ok(Inputs {
            arguments: args.into_iter().map(|x| x.unwrap_or(Self::Leaf)).collect(),
            callbacks,
        })
    }
}
