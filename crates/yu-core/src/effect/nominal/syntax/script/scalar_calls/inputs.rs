//! The caller has already evaluated and bound every argument. Record
//! the private input order once. Later calls look up the same names,
//! independent of field order, map iteration order or partial application.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Layout {
    Single(Base),
    Group,
    Tuple,
    Fixed,
    LiteralRecord,
}

impl Layout {
    pub(super) fn classify(local: &Env) -> Option<Self> {
        if local.names.len() == 1 {
            return match local.names.values().next()? {
                Data::Scalar(base, Expr::Read(_)) => Some(Self::Single(*base)),
                Data::Record(..) => Some(Self::Group),
                Data::Tuple(_) => Some(Self::Tuple),
                _ => None,
            };
        }
        let mut layout = Self::Group;
        for arg in local.names.values() {
            match arg {
                Data::Tuple(_) => return Some(Self::Tuple),
                Data::Scalar(_, Expr::Literal(_)) => layout = Self::Fixed,
                _ => (),
            }
        }
        Some(layout)
    }
}

pub(super) enum Inputs {
    Single(Base),
    Group(Box<[(String, Argument)]>),
}

pub(super) enum Argument {
    Scalar(Base),
    Tuple(Tree<Base>),
    // Literals remain in the original expressions. Exact equality includes
    // the raw bits of floating-point values, including signed zero.
    Fixed(Base, Box<Value>),
    Record(Option<String>, Box<[(String, Base)]>),
}

fn scalar(v: &Data) -> Option<(Base, usize)> {
    match v {
        Data::Scalar(base, Expr::Read(slot)) => Some((*base, *slot - 1)),
        _ => None,
    }
}

impl Inputs {
    pub(super) fn new(local: &Env, layout: Layout) -> Option<Self> {
        if let Layout::Single(base) = layout {
            return Some(Self::Single(base));
        }
        let mut args = Vec::with_capacity(local.names.len());
        let mut budget = tree::LIMIT;
        for (name, v) in local.names.iter() {
            let shape = match v {
                Data::Tuple(_) => {
                    Argument::Tuple(Tree::read(v, &mut budget, &|x| Some(scalar(x)?.0))?)
                }
                Data::Record(owner, fields) if !v.is_reference() && !fields.is_empty() => {
                    let mut layout = Vec::with_capacity(fields.len());
                    for (key, field) in fields.iter() {
                        layout.push((key.clone(), scalar(field)?.0));
                    }
                    layout.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                    Argument::Record(owner.clone(), layout.into_boxed_slice())
                }
                Data::Scalar(base, Expr::Literal(value)) => {
                    Argument::Fixed(*base, Box::new(value.clone()))
                }
                _ => Argument::Scalar(scalar(v)?.0),
            };
            args.push((name.to_owned(), shape));
        }
        args.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        Some(Self::Group(args.into_boxed_slice()))
    }

    pub(super) fn sources(&self, local: &Env) -> Option<smallvec::SmallVec<[usize; 4]>> {
        let mut slots = smallvec::SmallVec::new();
        let mut read = |v: &Data, expected| {
            let (base, slot) = scalar(v)?;
            slots.push(slot);
            (base == expected).then_some(())
        };
        match self {
            Self::Single(base) => read(local.names.values().next()?, *base)?,
            Self::Group(args) => {
                for (name, shape) in args {
                    let v = local.names.get(name)?;
                    match (shape, v) {
                        (Argument::Scalar(base), _) => read(v, *base)?,
                        (Argument::Tuple(tree), v) => tree.sources(v, &mut read)?,
                        (
                            Argument::Fixed(base, expected),
                            Data::Scalar(actual, Expr::Literal(value)),
                        ) if base == actual && expected.as_ref() == value => {}
                        (Argument::Record(owner, layout), Data::Record(actual, fields))
                            if owner == actual && layout.len() == fields.len() =>
                        {
                            for (key, base) in layout {
                                read(fields.get(key)?, *base)?;
                            }
                        }
                        _ => return None,
                    }
                }
            }
        }
        Some(slots)
    }

    // Keep even aliased arguments distinct. In particular, a global read
    // of the original slot must still fail the closed-body check.
    pub(super) fn bind(&self, d: &mut Driver<'_>, local: &mut Env) {
        let mut bind = |v: &mut Data| {
            let Data::Scalar(_, Expr::Read(slot)) = v else {
                unreachable!("validated scalar argument")
            };
            d.push(Expr::Read(*slot), Event::Private);
            *slot = d.cells.len();
        };
        match self {
            Self::Single(_) => bind(local.names.values_mut().next().unwrap()),
            Self::Group(args) => {
                for (name, shape) in args {
                    let v = local.names.get_mut(name).unwrap();
                    match (shape, v) {
                        (Argument::Scalar(_), v) => bind(v),
                        (Argument::Tuple(tree), v) => tree.bind(v, &mut bind),
                        (Argument::Fixed(..), _) => {}
                        (Argument::Record(_, layout), Data::Record(_, fields)) => {
                            let fields = Rc::make_mut(fields);
                            for (key, _) in layout {
                                bind(fields.get_mut(key).unwrap());
                            }
                        }
                        _ => unreachable!("validated record argument"),
                    }
                }
            }
        }
    }
}
