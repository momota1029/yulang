//! A constructor has a finite ordered product even when some fields
//! refer to the same family. Only direct children refer to its root slot.
use super::*;

pub(super) enum Payload {
    Empty,
    One(Field),
    Tuple(Box<[Field]>),
    Record(Box<[(String, Field)]>),
    Function,
}

#[derive(Clone, Copy)]
pub(super) enum Field {
    Scalar(Base),
    Parameter(usize),
    Child,
    Children,
}

impl Driver<'_> {
    pub(super) fn tree_fields(&self, family: TreeFamily) -> Option<Vec<Payload>> {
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
                    .map(|(k, ty)| {
                        let field = if layout.arity == 0 {
                            self.tree_field(name, ty.as_ref()?)?
                        } else {
                            Field::parameter(
                                self.parameter_field(name, layout.arity, shape, &shape.types[k])
                                    .ok()?,
                            )?
                        };
                        Some((k.clone(), field))
                    })
                    .collect::<Option<Box<[_]>>>()?;
                return Some(vec![Payload::Record(fields)]);
            }
        };
        if !self.types.product_patterns(owner) {
            return None;
        }
        let (_, layout) = self.types.layout(owner);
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
            let mut types = self.attached.parameter_fields.get(&key).map(|v| v.iter());
            let mut field = |ty: &Option<Node>| {
                let field = if let Some(types) = &mut types {
                    Field::parameter(*types.next()?)?
                } else {
                    self.tree_field(name, ty.as_ref()?)?
                };
                recursive |= matches!(field, Field::Child | Field::Children);
                Some(field)
            };
            let fields = shape.ordered.as_slice();
            payloads.push(if !shape.positional {
                Payload::Record(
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
        recursive.then_some(payloads)
    }

    fn tree_field(&self, name: &str, ty: &Node) -> Option<Field> {
        let actual = identifier(ty).ok()?;
        if ty.first_child().is_none() {
            return if actual == name {
                Some(Field::Child)
            } else {
                self.types_at(ty)
                    .aliases
                    .primitive_at(ty, &actual)
                    .map(Field::Scalar)
            };
        }
        if actual != "list" {
            return None;
        }
        let element = one(&one(ty, K::TypeApplyArgument).ok()?, K::TypeExpression).ok()?;
        (element.first_child().is_none() && identifier(&element).ok()? == name)
            .then_some(Field::Children)
    }
}

impl Payload {
    pub(super) fn template(
        &self,
        d: &mut Driver<'_>,
        owner: TreeFamily,
        tag: usize,
        root: usize,
        parameters: &mut [Option<usize>],
    ) -> Option<Data> {
        let label = match owner {
            TreeFamily::Enum(owner) => Some(Tag::Enum(Key { owner, tag })),
            TreeFamily::Struct(_) => None,
        };
        let name = match owner {
            TreeFamily::Enum(_) => None,
            TreeFamily::Struct(id) => Some(d.attached.layout_by_id(id)?.0.to_string()),
        };
        let mut slot = |f: Field| f.template(d, owner, root, parameters);
        let arg = match self {
            Self::Empty => return Some(Data::Symbol(label?, None)),
            Self::One(field) => slot(*field),
            Self::Tuple(fields) => Data::Tuple(fields.iter().copied().map(slot).collect()),
            Self::Record(fields) => Data::Record(
                name,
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
            P::Children => Self::Children,
            P::Scalar(base) => Self::Scalar(base),
            P::List(_) => return None,
        })
    }

    fn template(
        self,
        d: &mut Driver<'_>,
        owner: TreeFamily,
        root: usize,
        parameters: &mut [Option<usize>],
    ) -> Data {
        match self {
            Self::Parameter(i) => {
                // A shared layout, separate cells. Slots of different
                // instantiations belong to different tables.
                let slot = match parameters[i] {
                    Some(first) => {
                        let slot = d.pending_transfer(first, lists::center(&[]));
                        d.weak.ties.push((first, slot));
                        slot
                    }
                    None => d.pending(lists::center(&[])),
                };
                parameters[i].get_or_insert(slot);
                Data::Pending(slot)
            }
            Self::Scalar(base) => {
                let slot = d.transfer_cell(Expr::Literal(Driver::filler(base)));
                Data::Scalar(base, Expr::Read(slot + 1))
            }
            Self::Child | Self::Children => {
                let array = d.opaque(Kind::Closure);
                d.effects.origins.insert(array, root);
                if matches!(self, Self::Child) {
                    Data::Variant(array, None)
                } else {
                    let lo = d.transfer_cell(Expr::Literal(Driver::filler(Base::Int)));
                    let hi = d.transfer_cell(Expr::Literal(Driver::filler(Base::Int)));
                    Data::Packed(Rc::new(lists::Packed {
                        owner,
                        array,
                        lo,
                        hi,
                        origin: None,
                    }))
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
        let mut push = |field, x: &Data| -> Check<()> {
            match field {
                Field::Scalar(base) => sources.push(d.slot(x.clone().require(base, site)?)),
                Field::Parameter(_) => {
                    let from = match x {
                        Data::Pending(i) | Data::Sequence(i) => *i,
                        _ => d.slot(x.clone().scalar(site)?.1),
                    };
                    let to = first + sources.len();
                    d.same_layout(to, from, site)?;
                    d.weak.ties.push((to, from));
                    sources.push(from);
                }
                Field::Child => sources.push(self.node(d, x)?),
                Field::Children => {
                    let xs = self.list(d, x)?;
                    sources.extend([xs.array, xs.lo, xs.hi]);
                }
            }
            Ok(())
        };
        match (payload, arg) {
            (Payload::Empty, None) => (),
            (Payload::One(field), Some(x)) => push(*field, x)?,
            (Payload::Tuple(fields), Some(Data::Tuple(xs))) if fields.len() == xs.len() => {
                for (&field, x) in fields.iter().zip(xs.iter()) {
                    push(field, x)?;
                }
            }
            (Payload::Record(fields), Some(Data::Record(_, xs))) if fields.len() == xs.len() => {
                for (name, field) in fields {
                    push(*field, xs.get(name).ok_or_else(|| mismatch(site))?)?;
                }
            }
            _ => return Err(mismatch(site)),
        }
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
