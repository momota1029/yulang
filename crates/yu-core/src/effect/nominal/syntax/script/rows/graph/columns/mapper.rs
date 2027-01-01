//! MappedColumns.observe_map. Compute a reply once, bind it to its
//! lexical site, and specialize only its storage at each application.
use super::*;

#[cfg(test)]
mod applications;
#[cfg(test)]
mod paths;

#[derive(Clone)]
pub(super) enum Selection {
    Solved(AnyPosition),
    Open(Rc<Mapper>),
}

impl Selection {
    pub(super) fn read(
        g: &Graph,
        item: Id,
        port: Id,
        inputs: impl FnOnce() -> SelectionInputs,
    ) -> Option<Self> {
        // A whole-choice alias has no product head. Such a leaf
        // needs alternatives supplied by its incoming value edges.
        if !g.projects_top(port) && !g.has_list(port) {
            let mut choice = false;
            g.receiver_evidence(g.value_root(port), |k| {
                choice |= g.product_bounds.contains_key(&k) || g.branch_join(k)
            });
            if !choice {
                return None;
            }
        }
        let (ty, input) = g.selection_reply(item, port, inputs())?;
        if let Some(center) = ItemCenter::read(&ty, None, g.option_owner) {
            return Some(Self::Solved(Rc::new(center).position()?));
        }
        (choice_in(&ty) || joined_inputs(&ty) || ty.has_stored_tag(g.option_owner)).then(|| {
            Self::Open(Rc::new(Mapper {
                ty,
                input,
                option: g.option_owner,
            }))
        })
    }

    pub(super) fn bind(self, origins: impl FnOnce() -> PortMap<Origin>) -> ColumnPlan {
        match self {
            Self::Solved(position) => ColumnPlan::Dynamic(position),
            Self::Open(mapper) => ColumnPlan::Mapper(mapper, Rc::new(origins())),
        }
    }
}

impl Graph {
    // Specialize column_domains + Selection::read to a projected scalar
    // body. Only a reachable choice can produce an open captured mapper.
    pub(in super::super::super) fn direct_mapper(
        &mut self,
        f: &Definition,
        params: &LexicalPorts,
        ty: &Ty,
    ) {
        if params.len() < 2 || !joined_inputs(ty) {
            return;
        }
        let Some(Param::Pattern { node, .. }) = f.params.last() else {
            return;
        };
        let item = params.len() - 1;
        let mapper = Selection::Open(Rc::new(Mapper {
            ty: match ty {
                Ty::Output(ids, lower) => Ty::Output(ids.clone(), *lower),
                _ => unreachable!(),
            },
            input: Some(item),
            option: self.option_owner,
        }));
        let plan = mapper.bind(|| {
            params
                .iter()
                .map(|(name, &i)| {
                    (
                        i,
                        if i == item {
                            Origin::Item
                        } else {
                            Origin::Binding(name.to_owned())
                        },
                    )
                })
                .collect()
        });
        self.column_plans.push((node.clone(), plan));
    }
}

impl Mapper {
    pub(super) fn position(
        &self,
        origins: &PortMap<Origin>,
        item: Option<&AnyPosition>,
        shape: Option<&RowShape>,
        capture: &dyn Fn(&str) -> Option<ItemCenter<RowShape>>,
    ) -> Option<AnyPosition> {
        AnyPosition::mapper(&self.ty, self.input, item, shape, self.option, |id| {
            origins
                .get(&id)?
                .follow(&|| item_layout(item, shape), capture, &|_| None)
        })
    }
}

fn item_layout(
    item: Option<&AnyPosition>,
    shape: Option<&RowShape>,
) -> Option<ItemCenter<RowShape>> {
    if let Some(row) = shape {
        return Some(ItemCenter::Fixed(row.clone()));
    }
    item?.storage().map(Rc::unwrap_or_clone)
}

fn choice_in(ty: &Ty) -> bool {
    match ty {
        Ty::Union(_) => true,
        Ty::Product(fields, _) => fields.values().any(choice_in),
        Ty::Enum(_, item) | Ty::List(_, item, ..) => choice_in(item),
        _ => false,
    }
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(in super::super::super::super) struct Mapper {
    ty: Ty,
    input: Option<Id>,
    option: Option<usize>,
}

impl ItemCenter<RowShape> {
    // A tuple supplied by a loop is a fixed row. A capture may
    // already expose its product. Normalize both representations
    // at every product position and leave nominal records closed.
    fn product_columns(self) -> Self {
        match self {
            Self::Fixed(RowShape::Tuple(xs)) => Self::Product(
                xs.iter()
                    .enumerate()
                    .map(|(i, x)| (Field::Index(i), Self::Fixed(x.clone()).product_columns()))
                    .collect(),
                Default::default(),
            ),
            Self::Fixed(RowShape::Record(None, xs)) => {
                let mut optional = std::collections::BTreeSet::new();
                let fields = xs
                    .iter()
                    .map(|(name, x)| {
                        let key = Field::Name(name.clone());
                        let x = if let RowShape::OptionalField(inner) = x {
                            optional.insert(key.clone());
                            inner.as_ref()
                        } else {
                            x
                        };
                        (key, Self::Fixed(x.clone()).product_columns())
                    })
                    .collect();
                Self::Product(fields, optional)
            }
            Self::Product(fields, opts) => Self::Product(
                fields
                    .into_iter()
                    .map(|(k, v)| (k, v.product_columns()))
                    .collect(),
                opts,
            ),
            other => other,
        }
    }

    // A captured tuple can still be a product of values while the
    // same tuple from a loop already occupies fixed columns. Compare
    // the physical rows, preserving every tag of an open product.
    fn canonical(self) -> Self {
        if !matches!(self, Self::Fixed(_) | Self::Any)
            && let Some(row) = self.column_shape()
        {
            return Self::Fixed(row);
        }
        self
    }

    // A finite list may still hold its original products directly.
    // Keep precisely the common columns, with tags where they differ.
    pub(in super::super::super::super) fn merge_rows(&mut self, other: Self) {
        match (self, other) {
            (Self::Product(xs, x), Self::Product(ys, y)) if *x == y && xs.keys().eq(ys.keys()) => {
                for (a, b) in xs.values_mut().zip(ys.into_values()) {
                    a.merge_rows(b);
                }
            }
            (Self::List(a, x), Self::List(b, y)) if *a == b => {
                Rc::make_mut(x).merge_rows(Rc::unwrap_or_clone(y));
            }
            (Self::Opt(a, x), Self::Opt(b, y)) if *a == b => {
                Rc::make_mut(x).merge_rows(Rc::unwrap_or_clone(y));
            }
            (this, that) if *this != that => *this = Self::Any,
            _ => {}
        }
    }
}

impl ItemCenter {
    // Forget static bounds only when a tagged value is embedded in an
    // open layout. The result can initialize slots, never a type port.
    fn storage(&self) -> Option<ItemCenter<RowShape>> {
        use ItemCenter as Slot;
        Some(match self {
            Self::Any | Self::Union(_) => Slot::Any,
            Self::Fixed(b) => Slot::Fixed(b.shape()?),
            Self::List(kind, item) => Slot::List(*kind, Rc::new(item.storage()?)),
            Self::Opt(owner, item) => Slot::Opt(*owner, Rc::new(item.storage()?)),
            Self::Product(fields, optional) => Slot::Product(
                fields
                    .iter()
                    .map(|(k, v)| Some((k.clone(), v.storage()?)))
                    .collect::<Option<_>>()?,
                optional.clone(),
            ),
        })
    }
}

impl AnyPosition {
    pub(in super::super::super::super) fn storage(&self) -> Option<Rc<ItemCenter<RowShape>>> {
        Some(match self {
            Self::ProductFields {
                layout: ProductLayout::Open(row),
                ..
            } => row.clone(),
            Self::ProductFields {
                layout: ProductLayout::Solved(row),
                ..
            } => Rc::new(row.storage()?),
            Self::ProductFields { .. } => return None,
            Self::OptionPayload { owner, payload } => {
                Rc::new(ItemCenter::Opt(*owner, payload.storage()?))
            }
            Self::ListElement { kind, element } => {
                Rc::new(ItemCenter::List(*kind, element.storage()?))
            }
            Self::Item | Self::Alternatives(_) => Rc::new(ItemCenter::Any),
        })
    }

    fn mapper(
        ty: &Ty,
        input: Option<Id>,
        item: Option<&Self>,
        shape: Option<&RowShape>,
        option: Option<usize>,
        sibling: impl Fn(Id) -> Option<ItemCenter<RowShape>>,
    ) -> Option<Self> {
        if let Some(center) = ItemCenter::read(ty, input.zip(item), option) {
            return Rc::new(center).position();
        }
        let explicit = choice_in(ty);
        if !explicit && !joined_inputs(ty) && !ty.has_stored_tag(option) {
            return None;
        }
        // The tag carries its entire alternative. For a companion
        // column compare the actual layouts at this application.
        let value = |id| {
            if input == Some(id)
                && let Some(row) = item_layout(item, shape)
            {
                return Some(row);
            }
            sibling(id)
        };
        let layout = ItemCenter::<RowShape>::layout(ty, option, true, &|vars, b| {
            if vars.is_empty() && b != Bound::NEVER {
                return b.shape().map(ItemCenter::Fixed);
            }
            let supplied = |id| {
                let slot = value(id)?;
                if vars.len() > 1 || b != Bound::NEVER {
                    return Some(slot.canonical());
                }
                Some(slot)
            };
            let chosen = specialize(vars, b, &supplied);
            #[cfg(test)]
            {
                applications::record(vars, b, &supplied, chosen.as_ref());
                paths::record(vars, b, &supplied, chosen.as_ref());
            }
            Some(match chosen {
                Some(Agreement::Whole(row) | Agreement::Columns(row)) => row,
                // A known choice needs a packet even before its other
                // columns are bound. An unresolved join must wait for
                // the closure that supplies all of its inputs.
                None if explicit => ItemCenter::Any,
                None => return None,
            })
        })?;
        Rc::new(layout).position()
    }
}

// ColumnApplications.checked_iff compares whole layouts at one
// application. ColumnPaths.common_iff allows only the paths with
// matching heads when the whole layouts disagree. Neither decision
// equates the suppliers in the type graph.
enum Agreement {
    Whole(ItemCenter<RowShape>),
    Columns(ItemCenter<RowShape>),
}

fn specialize(
    vars: &[Id],
    bound: Bound,
    value: &impl Fn(Id) -> Option<ItemCenter<RowShape>>,
) -> Option<Agreement> {
    let mut ids = vars.iter();
    let first = if bound == Bound::NEVER {
        value(*ids.next()?)?
    } else {
        ItemCenter::Fixed(bound.shape()?)
    };
    let mut chosen = Agreement::Whole(first);
    for &id in ids {
        let next = value(id)?;
        let mut row = match chosen {
            Agreement::Whole(ref prev) if *prev == next => continue,
            Agreement::Whole(prev) => prev.product_columns(),
            Agreement::Columns(prev) => prev,
        };
        // ColumnPaths.no_early_packet. A known disagreement is
        // different from a missing layout, even if the missing
        // input comes later. Keep checking the rest of the inputs.
        if matches!(row, ItemCenter::Product(..)) {
            row.merge_rows(next.product_columns());
        } else {
            row = ItemCenter::Any;
        }
        chosen = Agreement::Columns(row);
    }
    Some(chosen)
}

impl Origin {
    fn follow(
        &self,
        item: &dyn Fn() -> Option<ItemCenter<RowShape>>,
        capture: &dyn Fn(&str) -> Option<ItemCenter<RowShape>>,
        reply: &dyn Fn(&str) -> Option<ItemCenter<RowShape>>,
    ) -> Option<ItemCenter<RowShape>> {
        use ItemCenter as Slot;
        let parent = |v: &Self| v.follow(item, capture, reply);
        Some(match self {
            Self::Item => item()?,
            Self::Binding(name) => capture(name)?,
            Self::Reply(name) => reply(name)?,
            Self::Element(v) => match parent(v)? {
                Slot::List(_, x) => Rc::unwrap_or_clone(x),
                Slot::Fixed(RowShape::List(x)) => Slot::Fixed(Rc::unwrap_or_clone(x)),
                _ => return None,
            },
            Self::Field(v, k) => match (k, parent(v)?) {
                (_, Slot::Product(mut fields, optional)) if !optional.contains(k) => {
                    fields.remove(k)?
                }
                (product::Field::Index(i), Slot::Fixed(RowShape::Tuple(fields))) => {
                    Slot::Fixed(fields.get(*i)?.clone())
                }
                (product::Field::Name(name), Slot::Fixed(RowShape::Record(None, fields))) => {
                    Slot::Fixed(fields.iter().find(|(k, _)| k == name)?.1.clone())
                }
                _ => return None,
            },
        })
    }

    pub(super) fn resolve(
        &self,
        item: Option<&RowShape>,
        capture: &dyn Fn(&str) -> Option<RowShape>,
        reply: &dyn Fn(&str) -> Option<RowShape>,
    ) -> Option<RowShape> {
        let ItemCenter::Fixed(row) = self.follow(
            &|| item.cloned().map(ItemCenter::Fixed),
            &|name| capture(name).map(ItemCenter::Fixed),
            &|name| reply(name).map(ItemCenter::Fixed),
        )?
        else {
            return None;
        };
        Some(row)
    }
}

impl Scheme {
    // Named functions, including imports and partial applications,
    // carry their solved result in the exported scheme.
    pub(in super::super::super::super) fn callback_position(
        &self,
        params: &[Param],
        capture: &dyn Fn(&str) -> Option<ItemCenter<RowShape>>,
        item: Option<&AnyPosition>,
        shape: Option<&RowShape>,
        option: Option<usize>,
    ) -> Option<AnyPosition> {
        let mut ty = &self.ty;
        let (_, earlier) = params.split_last()?;
        // A partial application stores its previous arguments by name.
        // Only a binder for a whole input denotes that input's layout.
        let mut bindings = PortMap::default();
        for param in earlier {
            let Ty::Arrow(input, _, out) = ty else {
                return None;
            };
            if let Ty::Input(id, _) = &**input
                && let Param::Pattern {
                    node, effective, ..
                } = param
            {
                bindings.insert(*id, (node, effective));
            }
            ty = out;
        }
        let Ty::Arrow(arg, _, result) = ty else {
            return None;
        };
        let input = match &**arg {
            Ty::Input(id, _) => Some(*id),
            _ => None,
        };
        AnyPosition::mapper(result, input, item, shape, option, |id| {
            let (node, effective) = bindings.get(&id)?;
            let binding = effective.open(node)?;
            if binding.head.kind() != K::IdentifierPattern {
                return None;
            }
            capture(&identifier(&binding.head).ok()?)
        })
    }
}
