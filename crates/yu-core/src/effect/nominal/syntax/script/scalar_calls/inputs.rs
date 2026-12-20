//! The caller has already evaluated and bound every argument. Record
//! the private input order once. Later calls look up the same names,
//! independent of field order, map iteration order or partial application.
use super::*;

pub(super) enum Inputs {
    Single(Base),
    Group(Box<[(String, Argument)]>),
}

pub(super) enum Argument {
    Scalar(Base),
    Record(Option<String>, Box<[(String, Base)]>),
}

fn scalar(v: &Data) -> Option<(Base, usize)> {
    match v {
        Data::Scalar(base, Expr::Read(slot)) => Some((*base, *slot - 1)),
        _ => None,
    }
}

impl Inputs {
    pub(super) fn new(local: &Env, single: Option<Base>) -> Option<Self> {
        if let Some(base) = single {
            return Some(Self::Single(base));
        }
        let mut args = Vec::with_capacity(local.names.len());
        for (name, v) in &local.names {
            let shape = match v {
                Data::Record(owner, fields) if !v.is_reference() && !fields.is_empty() => {
                    let mut layout = Vec::with_capacity(fields.len());
                    for (key, field) in fields.iter() {
                        layout.push((key.clone(), scalar(field)?.0));
                    }
                    layout.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                    Argument::Record(owner.clone(), layout.into_boxed_slice())
                }
                _ => Argument::Scalar(scalar(v)?.0),
            };
            args.push((name.clone(), shape));
        }
        args.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        Some(Self::Group(args.into_boxed_slice()))
    }

    pub(super) fn single(&self) -> Option<Base> {
        match self {
            Self::Single(base) => Some(*base),
            Self::Group(_) => None,
        }
    }

    pub(super) fn sources(&self, local: &Env) -> Option<smallvec::SmallVec<[usize; 4]>> {
        let mut slots = smallvec::SmallVec::new();
        let mut read = |v, expected| {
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
