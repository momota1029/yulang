//! §§4.1, 4.3, 4b.1. One preorder forest covers all domains and the
//! result so each port keeps its identity across the entire signature.
//! The wire format is flat. Deserialization and drop do not recurse.
use super::*;

#[cfg(test)]
mod tests;

#[derive(Serialize, Deserialize)]
pub(super) struct Signature {
    arity: u8,
    parts: Vec<Part>,
}

#[derive(Serialize, Deserialize)]
enum Part {
    Input(Id, Option<Union>),
    Output(Vec<Id>, Union),
    List(Id, Kind, Origin, Option<Union>),
    Tuple(Id, usize),
    Record(Id, Vec<String>),
}

#[derive(Serialize, Deserialize)]
enum Kind {
    List,
    Array,
    Literal,
}

#[derive(Clone, Copy, PartialEq, Serialize, Deserialize)]
enum Origin {
    Unknown,
    Construction,
    Declaration,
}

const MAX_DEPTH: usize = 32;
const MAX_PARTS: usize = 1024;
const MAX_ARITY: u8 = 128;

// A declared element supplies both bounds. Its product fields keep
// the input layout on the domain side while supplying fixed scalars.
#[derive(Clone, Copy)]
struct Position {
    input: bool,
    declared: bool,
}

impl Position {
    const DOMAIN: Self = Self {
        input: true,
        declared: false,
    };
    const RESULT: Self = Self {
        input: false,
        declared: false,
    };

    fn element(self, origin: Origin, scalar: bool) -> Self {
        Self {
            input: self.input && !scalar,
            declared: origin == Origin::Declaration,
        }
    }

    fn accepts_input(self) -> bool {
        self.input && !self.declared
    }

    fn accepts_output(self, ids: &[Id], lower: Union) -> bool {
        if self.declared {
            ids.is_empty() && lower != Union::NEVER
        } else {
            !self.input
        }
    }
}

impl Signature {
    pub(super) fn capture(mut ty: &Ty) -> Option<Self> {
        let mut signature = Self {
            arity: 0,
            parts: Vec::new(),
        };
        while let Ty::Arrow(input, row, next) = ty {
            if signature.arity == MAX_ARITY || !pure(row) {
                return None;
            }
            signature.push(input, Position::DOMAIN, MAX_DEPTH)?;
            signature.arity += 1;
            ty = next;
        }
        signature.push(ty, Position::RESULT, MAX_DEPTH)?;
        Some(signature)
    }

    fn push(&mut self, ty: &Ty, at: Position, depth: usize) -> Option<()> {
        if depth == 0 || self.parts.len() == MAX_PARTS {
            return None;
        }
        let upper = |b: Option<Bound>| match b {
            Some(b) => Some(Some(scalar(b)?)),
            None => Some(None),
        };
        match ty {
            Ty::Input(id, b) if at.accepts_input() => self.parts.push(Part::Input(*id, upper(*b)?)),
            Ty::Output(ids, b) if at.accepts_output(ids, b.scalars) => {
                self.parts.push(Part::Output(ids.clone(), scalar(*b)?))
            }
            Ty::List(id, item, b, ListHead::Known(kind, origin)) => {
                let kind = match kind {
                    Container::List => Kind::List,
                    Container::Array => Kind::Array,
                    Container::Literal => Kind::Literal,
                    Container::Vector | Container::Matrix => return None,
                };
                let origin = match origin {
                    ItemOrigin::Unknown => Origin::Unknown,
                    ItemOrigin::Construction => Origin::Construction,
                    ItemOrigin::Declaration => Origin::Declaration,
                };
                self.parts.push(Part::List(*id, kind, origin, upper(*b)?));
                // Boundary::read exposes a scalar center as a producer
                // even on the domain side of a pure arrow.
                self.push(
                    item,
                    at.element(origin, matches!(item.as_ref(), Ty::Output(..))),
                    depth - 1,
                )?;
            }
            Ty::Product(fields, layout)
                if layout.input == at.input
                    && layout.closed()
                    && layout.reads.is_none()
                    && layout.enum_parameters.is_none()
                    && layout.declaration.is_some() == at.declared
                    && !fields.is_empty()
                    && fields.len() < MAX_PARTS - self.parts.len() =>
            {
                if let Some(declaration) = &layout.declaration
                    && !declaration
                        .written
                        .iter()
                        .map(|(key, &required)| (key, required))
                        .eq(fields
                            .keys()
                            .map(|key| (key, matches!(key, Field::Name(_)))))
                {
                    return None;
                }
                let part = if product::tuple(fields) {
                    if !fields
                        .keys()
                        .enumerate()
                        .all(|(i, k)| k == &Field::Index(i))
                    {
                        return None;
                    }
                    Part::Tuple(layout.id, fields.len())
                } else {
                    let names = fields
                        .keys()
                        .map(|k| match k {
                            Field::Name(name) if !name.is_empty() => Some(name.clone()),
                            _ => None,
                        })
                        .collect::<Option<_>>()?;
                    Part::Record(layout.id, names)
                };
                self.parts.push(part);
                for field in fields.values() {
                    self.push(field, at, depth - 1)?;
                }
            }
            _ => return None,
        }
        Some(())
    }
}

impl Signature {
    pub(super) fn restore(self) -> Option<Ty> {
        let mut parts = self.parts.into_iter();
        let mut args = smallvec::SmallVec::<[Arc<Ty>; 2]>::new();
        for _ in 0..self.arity {
            args.push(Arc::new(Part::read(
                &mut parts,
                Position::DOMAIN,
                MAX_DEPTH,
            )?));
        }
        let mut ty = Part::read(&mut parts, Position::RESULT, MAX_DEPTH)?;
        if !parts.as_slice().is_empty() {
            return None;
        }
        for arg in args.into_iter().rev() {
            ty = Ty::Arrow(arg, Arc::new(ArrowRows::pure_application()), Arc::new(ty));
        }
        Some(ty)
    }
}

impl Part {
    fn read(parts: &mut std::vec::IntoIter<Self>, at: Position, depth: usize) -> Option<Ty> {
        let depth = depth.checked_sub(1)?;
        let upper = |b: Option<Union>| match b {
            Some(b) => Some(Some(bound(b)?)),
            None => Some(None),
        };
        let (id, fields) = match parts.next()? {
            Self::Input(id, b) if at.accepts_input() => return Some(Ty::Input(id, upper(b)?)),
            Self::Output(ids, b) if at.accepts_output(&ids, b) => {
                return Some(Ty::Output(ids, bound(b)?));
            }
            Self::List(id, kind, origin, b) => {
                let kind = match kind {
                    Kind::List => Container::List,
                    Kind::Array => Container::Array,
                    Kind::Literal => Container::Literal,
                };
                let scalar = matches!(parts.as_slice().first()?, Self::Output(..));
                let item = Self::read(parts, at.element(origin, scalar), depth)?;
                let origin = match origin {
                    Origin::Unknown => ItemOrigin::Unknown,
                    Origin::Construction => ItemOrigin::Construction,
                    Origin::Declaration => ItemOrigin::Declaration,
                };
                return Some(Ty::List(
                    id,
                    Box::new(item),
                    upper(b)?,
                    ListHead::Known(kind, origin),
                ));
            }
            Self::Tuple(id, len) if len > 0 && len <= parts.len() => {
                let mut fields = Product::new();
                for index in 0..len {
                    fields.insert(Field::Index(index), Self::read(parts, at, depth)?);
                }
                (id, fields)
            }
            Self::Record(id, keys)
                if !keys.is_empty()
                    && keys.len() <= parts.len()
                    && !keys[0].is_empty()
                    && keys.windows(2).all(|w| w[0] < w[1]) =>
            {
                let mut fields = Product::new();
                for name in keys {
                    fields.insert(Field::Name(name), Self::read(parts, at, depth)?);
                }
                (id, fields)
            }
            _ => return None,
        };
        let declaration = at.declared.then(|| {
            let written = fields
                .keys()
                .map(|k| (k.clone(), matches!(k, Field::Name(_))))
                .collect();
            Arc::new(defaults::RecordPresence { written })
        });
        let layout = Layout {
            id,
            input: at.input,
            reads: None,
            enum_parameters: None,
            optional: Default::default(),
            auto: false,
            sources: Vec::new(),
            retain_field_view: false,
            declaration,
            spread: None,
            open: false,
        };
        Some(Ty::Product(fields, Box::new(layout)))
    }
}

impl Signature {
    pub(super) fn annotated(&self, i: Id, bound: Union) -> bool {
        self.parts.iter().any(|part| {
            matches!(
                part,
                Part::Input(id, Some(b)) | Part::List(id, _, _, Some(b)) if (*id, *b) == (i, bound)
            )
        })
    }

    pub(super) fn formals(&self, dispatch: &Dispatch) -> Option<smallvec::SmallVec<[Id; 4]>> {
        if !(1..=MAX_ARITY).contains(&self.arity) || self.parts.len() > MAX_PARTS {
            return None;
        }
        let mut inputs = smallvec::SmallVec::<[Id; 4]>::new();
        for (index, part) in self.parts.iter().enumerate() {
            let id = match part {
                Part::Output(..) => continue,
                Part::Input(id, _) => {
                    inputs.push(*id);
                    *id
                }
                Part::Tuple(id, _) | Part::Record(id, _) => *id,
                Part::List(id, _, origin, upper) => {
                    // A scalar annotation fixes the entire element interval.
                    // Structured centers carry the declaration on their layout.
                    match (upper, origin, self.parts.get(index + 1)?) {
                        (Some(hi), Origin::Declaration, Part::Output(ids, lo))
                            if ids.is_empty() && hi == lo => {}
                        (None, Origin::Unknown | Origin::Construction, Part::Output(..)) => (),
                        (None, _, Part::List(..) | Part::Tuple(..) | Part::Record(..)) => (),
                        _ => return None,
                    }
                    *id
                }
            };
            if !dispatch.has_port(id) {
                return None;
            }
        }
        inputs.sort_unstable();
        Some(inputs)
    }

    // An empty literal binds its own center at this exact occurrence.
    // A layout ID or a sibling center is not a scalar supplier.
    pub(super) fn outputs_closed(&self, local: impl Fn(&Id) -> bool) -> bool {
        self.parts.iter().enumerate().all(|(index, part)| {
            let Part::Output(ids, lower) = part else {
                return true;
            };
            if let [id] = ids.as_slice()
                && *lower == Union::NEVER
                && index > 0
                && matches!(&self.parts[index - 1], Part::List(i, _, Origin::Unknown, None) if i == id)
            {
                return true;
            }
            ids.windows(2).all(|w| w[0] < w[1]) && ids.iter().all(&local)
        })
    }
}
