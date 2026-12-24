//! The type parameter of a family can itself be a finite product. Keep
//! a shape per parameter, never an example value or a branch's registers.
//! Subsequent occurrences must have the same owner, labels and arity.
use super::payload::Field;
use super::*;

impl Argument {
    fn shape(x: &Data, depth: usize, budget: &mut usize, site: &Node) -> Check<Self> {
        if *budget == 0 || depth > PRODUCT_DEPTH {
            return Err(unsupported(site));
        }
        *budget -= 1;
        Ok(match x {
            Data::Tuple(xs) => Self::Tuple(
                xs.iter()
                    .map(|v| Self::shape(v, depth + 1, budget, site))
                    .collect::<Check<_>>()?,
            ),
            Data::Record(name, fields) => {
                let mut entries: Vec<_> = fields.iter().collect();
                entries.sort_unstable_by_key(|(key, _)| *key);
                Self::Record(
                    name.clone(),
                    entries
                        .into_iter()
                        .map(|(k, v)| Ok((k.clone(), Self::shape(v, depth + 1, budget, site)?)))
                        .collect::<Check<_>>()?,
                )
            }
            _ => Self::Cell,
        })
    }

    pub(super) fn template(&self, cell: &mut impl FnMut() -> Data) -> Data {
        match self {
            Self::Cell => cell(),
            Self::Tuple(fields) => Data::Tuple(fields.iter().map(|f| f.template(cell)).collect()),
            Self::Record(name, fields) => Data::Record(
                name.clone(),
                Rc::new(
                    fields
                        .iter()
                        .map(|(k, f)| (k.clone(), f.template(cell)))
                        .collect(),
                ),
            ),
        }
    }

    pub(super) fn visit(
        &self,
        x: &Data,
        site: &Node,
        cell: &mut impl FnMut(&Data) -> Check<()>,
    ) -> Check<()> {
        match (self, x) {
            (Self::Cell, x) => cell(x)?,
            (Self::Tuple(fields), Data::Tuple(xs)) if fields.len() == xs.len() => {
                for (field, x) in fields.iter().zip(xs.iter()) {
                    field.visit(x, site, cell)?;
                }
            }
            (Self::Record(name, fields), Data::Record(other, xs))
                if name == other && fields.len() == xs.len() =>
            {
                for (k, field) in fields {
                    field.visit(xs.get(k).ok_or_else(|| mismatch(site))?, site, cell)?;
                }
            }
            _ => return Err(mismatch(site)),
        }
        Ok(())
    }

    // Shape discovery never executes a branch. Follow only positions
    // resolved as recursive by the declaration, and never unfold a
    // recursive recipe. Shared inputs are visited at most once.
    pub(super) fn resolve(
        d: &Driver<'_>,
        owner: TreeFamily,
        fields: &[Payload],
        value: Option<&Data>,
        hint: Option<rows::TreePort<'_>>,
        site: &Node,
    ) -> Check<Vec<Self>> {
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
                        work.extend(xs.iter().rev());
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
                            args[i] = Some(Self::shape(x, 0, &mut budget, site)?);
                            left -= 1;
                        }
                        Field::Child | Field::Children | Field::Optional => work.push(x),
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
        Ok(args.into_iter().map(Option::unwrap_or_default).collect())
    }
}
