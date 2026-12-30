//! A constructor has a finite ordered product even when some fields
//! refer to the same family. Only direct children refer to its root slot.
use super::*;

pub(super) enum Payload {
    Empty,
    One(Field),
    Tuple(Box<[Field]>),
    Record(Option<String>, Box<[(String, Field)]>),
    Function,
}

#[derive(Clone, Copy)]
pub(super) enum Field {
    Scalar(Base),
    Parameter(usize),
    Child,
    Optional,
    Children(Option<lists::Entry>),
}

impl Driver<'_> {
    pub(super) fn tree_fields(&self, family: TreeFamily) -> Option<Vec<Payload>> {
        let (fields, recursive) = self.family_fields(family)?;
        recursive.then_some(fields)
    }

    // A family that does not refer to itself is an ordinary static sum.
    // It needs a table only as the changing state of a recursion, and
    // only if every payload has a known layout before any tag is seen.
    pub(super) fn state_fields(&self, family: TreeFamily) -> Option<Vec<Payload>> {
        let (fields, _) = self.family_fields(family)?;
        let closed = |f: &Payload| !matches!(f, Payload::Function);
        fields.iter().all(closed).then_some(fields)
    }

    fn family_fields(&self, family: TreeFamily) -> Option<(Vec<Payload>, bool)> {
        let owner = match family {
            TreeFamily::Enum(owner) => owner,
            TreeFamily::Struct(id) => {
                let (name, layout) = self.attached.layout_by_id(id)?;
                if !layout.recursive {
                    return None;
                }
                let shape = self.shapes.get(name.as_ref())?;
                let fields = shape
                    .ordered
                    .iter()
                    .map(|(k, _)| {
                        let field = Field::parameter(
                            self.parameter_field(name, layout.arity, shape, &shape.types[k])
                                .ok()?,
                        )?;
                        Some((k.clone(), field))
                    })
                    .collect::<Option<Box<[_]>>>()?;
                return Some((vec![Payload::Record(Some(name.to_string()), fields)], true));
            }
        };
        let (arity, layout) = self.types.layout(owner);
        let name = self.types.enum_name(owner);
        let mut recursive = false;
        let mut payloads = Vec::with_capacity(self.types.count(owner));
        for tag in 0..self.types.count(owner) {
            let key = Key { owner, tag };
            if !self.types.unary(key) {
                payloads.push(Payload::Empty);
                continue;
            }
            if let Some(i) = layout[tag] {
                payloads.push(Payload::One(Field::Parameter(i)));
                continue;
            }
            let layout = self.attached.variants.get(&Tag::Enum(key))?;
            let shape = &self.shapes[layout];
            if shape.positional
                && let [(_, Some(ty))] = shape.ordered.as_slice()
                && ty.descendants().any(|n| n.kind() == K::TypeArrowTail)
            {
                // These cases keep their individual code and protection
                // history. They are collected from actual inputs.
                payloads.push(Payload::Function);
                continue;
            }
            // A single tuple argument and several positional arguments
            // both occupy a Data::Tuple inside the constructor. The
            // declaration still decides arity at construction and matching.
            if shape.positional
                && let [(_, Some(ty))] = shape.ordered.as_slice()
                && let Ok(group) = one(ty, K::ParenthesizedTypeGroup)
                && product::comma(&group)
            {
                let fields = group
                    .children()
                    .map(|ty| {
                        let field =
                            Field::parameter(self.parameter_field(name, arity, shape, &ty).ok()?)?;
                        recursive |=
                            matches!(field, Field::Child | Field::Optional | Field::Children(_));
                        Some(field)
                    })
                    .collect::<Option<Box<[_]>>>()?;
                payloads.push(Payload::Tuple(fields));
                continue;
            }
            if shape.positional
                && let [(_, Some(ty))] = shape.ordered.as_slice()
                && let Some(name) = self.closed_record_owner(ty)
            {
                let layout = self.attached.layouts.get(name.as_str())?;
                if layout.recursive || layout.nested() || self.shapes.get(&name)?.positional {
                    return None;
                }
                let fields = layout
                    .fields
                    .as_ref()?
                    .iter()
                    .map(|(key, column)| {
                        let attached::Column::Fixed(base) = column else {
                            return None;
                        };
                        Some((key.clone(), Field::Scalar(*base)))
                    })
                    .collect::<Option<_>>()?;
                payloads.push(Payload::Record(Some(name), fields));
                continue;
            }
            let mut types = self.attached.parameter_fields.get(&key).map(|v| v.iter());
            let mut field = |ty: &Option<Node>| {
                let field = if let Some(types) = &mut types {
                    Field::parameter(*types.next()?)?
                } else {
                    Field::parameter(
                        self.parameter_field(name, arity, shape, ty.as_ref()?)
                            .ok()?,
                    )?
                };
                recursive |= matches!(field, Field::Child | Field::Optional | Field::Children(_));
                Some(field)
            };
            let fields = shape.ordered.as_slice();
            payloads.push(if !shape.positional {
                Payload::Record(
                    None,
                    fields
                        .iter()
                        .map(|(k, ty)| Some((k.clone(), field(ty)?)))
                        .collect::<Option<_>>()?,
                )
            } else if let [(_, ty)] = fields {
                Payload::One(field(ty)?)
            } else {
                Payload::Tuple(
                    fields
                        .iter()
                        .map(|(_, ty)| field(ty))
                        .collect::<Option<_>>()?,
                )
            });
        }
        Some((payloads, recursive))
    }
}

pub(super) struct Parameters<'a> {
    pub(super) callbacks: &'a [usize],
    pub(super) inputs: Vec<(&'a Argument, Option<usize>)>,
    pub(super) choices: Vec<(usize, Rc<Argument>)>,
}

impl Payload {
    pub(super) fn visit<'a>(
        &self,
        arg: Option<&'a Data>,
        site: &Node,
        mut push: impl FnMut(Field, &'a Data) -> Check<()>,
    ) -> Check<()> {
        match (self, arg) {
            (Payload::Empty, None) => (),
            (Payload::One(field), Some(x)) => push(*field, x)?,
            (Payload::Tuple(fields), Some(Data::Tuple(xs))) if fields.len() == xs.len() => {
                for (&field, x) in fields.iter().zip(xs.iter()) {
                    push(field, x)?;
                }
            }
            (Payload::Record(owner, fields), Some(Data::Record(name, xs)))
                if owner == name && fields.len() == xs.len() =>
            {
                for (name, field) in fields {
                    push(*field, xs.get(name).ok_or_else(|| mismatch(site))?)?;
                }
            }
            _ => return Err(mismatch(site)),
        }

        Ok(())
    }

    pub(super) fn needs_option(&self) -> bool {
        match self {
            Self::One(Field::Optional) => true,
            Self::Tuple(fields) => fields.iter().any(|f| matches!(f, Field::Optional)),
            Self::Record(_, fields) => fields.iter().any(|(_, f)| matches!(f, Field::Optional)),
            _ => false,
        }
    }
    pub(super) fn entry_types(&self, add: &mut impl FnMut(lists::Entry)) {
        let mut field = |f| {
            if let Field::Children(Some(entry)) = f {
                add(entry);
            }
        };
        match self {
            Self::One(f) => field(*f),
            Self::Tuple(fields) => fields.iter().for_each(|f| field(*f)),
            Self::Record(_, fields) => fields.iter().for_each(|(_, f)| field(*f)),
            _ => (),
        }
    }
    pub(super) fn template(
        &self,
        d: &mut Driver<'_>,
        owner: TreeFamily,
        tag: usize,
        root: usize,
        optional: Option<&Optional>,
        parameters: &mut Parameters<'_>,
    ) -> Option<Data> {
        let label = match owner {
            TreeFamily::Enum(owner) => Some(Tag::Enum(Key { owner, tag })),
            TreeFamily::Struct(_) => None,
        };
        let mut slot = |f: Field| f.template(d, owner, root, optional, parameters);
        let arg = match self {
            Self::Empty => return Some(Data::Symbol(label?, None)),
            Self::One(field) => slot(*field),
            Self::Tuple(fields) => Data::Tuple(fields.iter().copied().map(slot).collect()),
            Self::Record(name, fields) => Data::Record(
                name.clone(),
                Rc::new(fields.iter().map(|(k, f)| (k.clone(), slot(*f))).collect()),
            ),
            Self::Function => return None,
        };
        Some(match label {
            Some(tag) => tag.build(arg),
            None => arg,
        })
    }
}

impl Field {
    fn parameter(field: attached::ParameterField) -> Option<Self> {
        use attached::ParameterField as P;
        Some(match field {
            P::Input(i) => Self::Parameter(i),
            P::Child => Self::Child,
            P::Optional => Self::Optional,
            P::Children(entry) => Self::Children(entry),
            P::Scalar(base) => Self::Scalar(base),
            P::List(_) | P::Application(_) => return None,
        })
    }

    fn template(
        self,
        d: &mut Driver<'_>,
        owner: TreeFamily,
        root: usize,
        optional: Option<&Optional>,
        parameters: &mut Parameters<'_>,
    ) -> Data {
        match self {
            Self::Parameter(i) => {
                // A shared layout, separate cells. Slots of different
                // instantiations belong to different tables.
                let (shape, start) = &mut parameters.inputs[i];
                if parameters.callbacks.contains(&i) {
                    let slot = d.opaque(Kind::Closure);
                    if let Some(root) = *start {
                        d.effects.origins.insert(slot, root);
                    } else {
                        d.effects.closures.insert(slot, Rc::new([]));
                        *start = Some(slot);
                    }
                    return Data::Closure(slot);
                }
                let mut source = *start;
                start.get_or_insert(d.cells.len());
                shape.tree_template(d, &mut source, &mut parameters.choices)
            }
            Self::Scalar(base) => {
                let slot = d.transfer_cell(Expr::Literal(Driver::filler(base)));
                Data::Scalar(base, Expr::Read(slot + 1))
            }
            Self::Optional => {
                let slot = d.opaque(Kind::Closure);
                d.effects
                    .origins
                    .insert(slot, optional.expect("declared option").root);
                Data::Variant(slot, None)
            }
            Self::Child | Self::Children(_) => {
                let array = d.opaque(Kind::Closure);
                d.effects.origins.insert(array, root);
                if let Self::Children(entry) = self {
                    let lo = d.transfer_cell(Expr::Literal(Driver::filler(Base::Int)));
                    let hi = d.transfer_cell(Expr::Literal(Driver::filler(Base::Int)));
                    Data::Packed(Rc::new(lists::Packed {
                        owner,
                        entry,
                        array,
                        lo,
                        hi,
                        origin: None,
                    }))
                } else {
                    Data::Variant(array, None)
                }
            }
        }
    }
}

impl Pack<'_> {
    pub(super) fn stage(
        &mut self,
        d: &mut Driver<'_>,
        payload: &Payload,
        arg: Option<&Data>,
        first: usize,
    ) -> Check<()> {
        let mut sources = smallvec::SmallVec::<[usize; 4]>::new();
        let site = self.site;
        let push = |field, x: &Data| -> Check<()> {
            match field {
                Field::Scalar(base) => sources.push(d.slot(x.clone().require(base, site)?)),
                Field::Parameter(i) if self.tree.callbacks.contains_key(&i) => {
                    sources.push(d.stage_tree_callback(self.tree.callbacks[&i], x, site)?);
                }
                Field::Parameter(i) => {
                    self.tree.arguments[i].tree_visit(x, site, &mut |x, choice| {
                        if choice {
                            let to = first + sources.len();
                            d.assign_choice(to, x.clone(), site)?;
                            // A later child can reuse the parent's scratch.
                            let saved = d.copy_closure(to, site)?;
                            d.steps.push(Step::Set {
                                to: saved,
                                from: to,
                            });
                            sources.push(saved);
                            return Ok(());
                        }
                        let from = match x {
                            Data::Pending(i) | Data::Sequence(i) => *i,
                            _ => d.slot(x.clone().scalar(site)?.1),
                        };
                        let to = first + sources.len();
                        d.same_layout(to, from, site)?;
                        d.weak.ties.push((to, from));
                        sources.push(from);
                        Ok(())
                    })?
                }
                Field::Child => sources.push(self.node(d, x)?),
                Field::Optional => sources.push(self.optional(d, x)?),
                Field::Children(entry) => {
                    let xs = self.list(d, x)?;
                    if xs.entry != entry {
                        return Err(mismatch(site));
                    }
                    sources.extend([xs.array, xs.lo, xs.hi]);
                }
            }
            Ok(())
        };
        payload.visit(arg, site, push)?;
        // RecursiveProducts.capture. Packing a later sibling may use
        // this same recipe. Its scratch is live only until the next Make.
        for (n, from) in sources.into_iter().enumerate() {
            d.steps.push(Step::Set {
                to: first + n,
                from,
            });
        }
        Ok(())
    }
}
