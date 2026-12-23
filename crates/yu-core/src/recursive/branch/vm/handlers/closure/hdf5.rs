//! The provider sees the same immutable fields as a source handler.
//! The read response uses the compiler's ordinary product reply recipe.
use super::super::super::lists::List;
use super::*;
use crate::{interval::Base, recursive::branch::Value};
use num_bigint::BigInt;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum Hdf5Op {
    Open,
    Create,
    Rows,
    Cols,
    RowIds,
    ColIds,
    Read,
    Write,
    Save,
    Close,
}

#[cfg_attr(
    not(all(feature = "hdf5-system", not(target_family = "wasm"))),
    expect(dead_code)
)]
pub(crate) enum Hdf5Request<'a> {
    Open(&'a [Value], &'a str, bool),
    Create(&'a [Value], &'a str, bool, &'a [Value], &'a [Value]),
    Extent(&'a BigInt, usize),
    Labels(&'a BigInt, usize, [&'a BigInt; 2]),
    Read(&'a BigInt, [&'a BigInt; 4]),
    Write(
        &'a BigInt,
        [&'a BigInt; 4],
        &'a [f64],
        &'a [Value],
        &'a [Value],
    ),
    Save(&'a BigInt),
    Close(&'a BigInt),
}

#[cfg_attr(
    not(all(feature = "hdf5-system", not(target_family = "wasm"))),
    expect(dead_code)
)]
pub(crate) enum Hdf5Reply {
    Number(usize),
    Names(Vec<String>),
    Block(Vec<f64>, Vec<usize>, Vec<usize>),
    Unit,
}

impl Hdf5Op {
    pub(in super::super) fn valid(
        self,
        q: &Send,
        tag: Option<usize>,
        pc: usize,
        steps: &[Step],
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let scalar = |i| kind(i) == Kind::Scalar && mask(i) == Some(Union::atom(Base::Int));
        let list = |i, b| kind(i) == Kind::List && mask(i) == Some(Union::atom(b));
        let packet = |i| kind(i) == Kind::Closure;
        let input = match self {
            Self::Rows | Self::Cols | Self::Save | Self::Close => q.payload.is_some_and(scalar),
            _ => q.payload.is_some_and(packet),
        };
        input && match self {
            Self::Read => q.reply.is_some_and(packet) && tag.is_some_and(|t| {
                t < pc
                    && matches!(
                        Closing::recipe(steps,t),
                        Some([Source::Cell(v),Source::Cell(na),Source::Cell(nan)])
                            if list(*v,Base::Float) && list(*na,Base::Int) && list(*nan,Base::Int)
                    )
            }),
            _ if tag.is_some() => false,
            Self::Open | Self::Create | Self::Rows | Self::Cols => q.reply.is_some_and(scalar),
            Self::RowIds | Self::ColIds => q.reply.is_some_and(|i| list(i, Base::Str)),
            Self::Write | Self::Save | Self::Close => q.reply.is_none(),
        }
    }

    pub(in super::super) fn reply(
        self,
        tag: Option<usize>,
        input: &Slot,
        provider: impl FnOnce(RequestKind<'_>) -> Option<Response>,
    ) -> Option<Option<Slot>> {
        fn int(x: &Slot) -> Option<&BigInt> {
            if let Value::Num(n) = &x.atom()?.value {
                Some(n)
            } else {
                None
            }
        }
        let fields = match input {
            Slot::Closure(c) => c.fields.as_ref(),
            _ => std::slice::from_ref(input),
        };
        let values;
        let request = match (self, fields) {
            (Self::Open | Self::Create, [Slot::List(path), name, order, ids @ ..]) => {
                let (Value::Text(name), Value::Bit(order)) =
                    (&name.atom()?.value, &order.atom()?.value)
                else {
                    return None;
                };
                match (self, ids) {
                    (Self::Open, []) => Hdf5Request::Open(path.slice(), name, *order),
                    (Self::Create, [Slot::List(rows), Slot::List(cols)]) => {
                        Hdf5Request::Create(path.slice(), name, *order, rows.slice(), cols.slice())
                    }
                    _ => return None,
                }
            }
            (Self::Rows | Self::Cols, [id]) => {
                Hdf5Request::Extent(int(id)?, usize::from(self == Self::Cols))
            }
            (Self::RowIds | Self::ColIds, [id, a, b]) => Hdf5Request::Labels(
                int(id)?,
                usize::from(self == Self::ColIds),
                [int(a)?, int(b)?],
            ),
            (Self::Read, [id, a, b, c, d]) => {
                Hdf5Request::Read(int(id)?, [int(a)?, int(b)?, int(c)?, int(d)?])
            }
            (
                Self::Write,
                [
                    id,
                    a,
                    b,
                    c,
                    d,
                    Slot::List(v),
                    Slot::List(na),
                    Slot::List(nan),
                ],
            ) => {
                values = v.as_floats()?;
                Hdf5Request::Write(
                    int(id)?,
                    [int(a)?, int(b)?, int(c)?, int(d)?],
                    &values,
                    na.slice(),
                    nan.slice(),
                )
            }
            (Self::Save, [id]) => Hdf5Request::Save(int(id)?),
            (Self::Close, [id]) => Hdf5Request::Close(int(id)?),
            _ => return None,
        };
        let Response::Hdf5(reply) = provider(RequestKind::Hdf5(request))? else {
            return None;
        };
        let indices = |xs: Vec<usize>| {
            Slot::List(List::leaf(
                xs.into_iter().map(|i| Value::Num(i.into())).collect(),
            ))
        };
        match (self, reply) {
            (Self::Open | Self::Create | Self::Rows | Self::Cols, Hdf5Reply::Number(n)) => {
                Some(Some(Slot::scalar(Value::Num(n.into()))))
            }
            (Self::RowIds | Self::ColIds, Hdf5Reply::Names(names)) => Some(Some(Slot::List(
                List::leaf(names.into_iter().map(|s| Value::Text(s.into())).collect()),
            ))),
            (Self::Read, Hdf5Reply::Block(values, na, nan)) => {
                Some(Some(Slot::Closure(Rc::new(Closure {
                    tag: tag?,
                    fields: Fields::Pack(Box::new([
                        Slot::List(List::floats(values)),
                        indices(na),
                        indices(nan),
                    ])),
                }))))
            }
            (Self::Close | Self::Save | Self::Write, Hdf5Reply::Unit) => Some(None),
            _ => None,
        }
    }
}
