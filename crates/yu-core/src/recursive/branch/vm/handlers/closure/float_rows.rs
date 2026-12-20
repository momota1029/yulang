//! §8.5. The provider borrows a row for the duration of a push.
//! A reply owns its values even after the table is closed.
use super::super::super::lists::List;
use super::super::{Kind, RequestKind, Response, Send, Slot, Union};
use crate::{interval::Base, recursive::branch::Value};
use num_bigint::BigInt;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum RowOp {
    Create,
    Push,
    Get,
    Close,
}

// Wasm permits a handler but has no terminal provider for these packets.
#[cfg_attr(target_family = "wasm", expect(dead_code))]
pub(crate) enum RowRequest<'a> {
    Create,
    Push(&'a BigInt, &'a [f64]),
    Get(&'a BigInt, &'a BigInt),
    Close(&'a BigInt),
}

#[cfg_attr(target_family = "wasm", expect(dead_code))]
pub(crate) enum RowReply {
    Id(BigInt),
    Row(Vec<f64>),
    Unit,
}

impl RowOp {
    pub(in super::super) fn valid(
        self,
        q: &Send,
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let int = |i| kind(i) == Kind::Scalar && mask(i) == Some(Union::atom(Base::Int));
        let row = |i| kind(i) == Kind::List && mask(i) == Some(Union::atom(Base::Float));
        let pair = |i| kind(i) == Kind::Closure;
        match self {
            Self::Create => q.payload.is_none() && q.reply.is_some_and(int),
            Self::Push => q.payload.is_some_and(pair) && q.reply.is_none(),
            Self::Get => q.payload.is_some_and(pair) && q.reply.is_some_and(row),
            Self::Close => q.payload.is_some_and(int) && q.reply.is_none(),
        }
    }

    pub(in super::super) fn reply(
        self,
        payload: Option<&Slot>,
        provider: impl FnOnce(RequestKind<'_>) -> Option<Response>,
    ) -> Option<Option<Slot>> {
        fn int(x: &Slot) -> Option<&BigInt> {
            let Value::Num(n) = &x.atom()?.value else {
                return None;
            };
            Some(n)
        }
        let values;
        let op = match (self, payload) {
            (Self::Create, None) => RowRequest::Create,
            (Self::Close, Some(id)) => RowRequest::Close(int(id)?),
            (Self::Push | Self::Get, Some(Slot::Closure(packet))) => {
                let [id, arg] = packet.fields.as_ref() else {
                    return None;
                };
                if self == Self::Push {
                    let Slot::List(row) = arg else { return None };
                    values = row.as_floats()?;
                    RowRequest::Push(int(id)?, &values)
                } else {
                    RowRequest::Get(int(id)?, int(arg)?)
                }
            }
            _ => return None,
        };
        let Response::Rows(reply) = provider(RequestKind::Rows(op))? else {
            return None;
        };
        match (self, reply) {
            (Self::Create, RowReply::Id(id)) => Some(Some(Slot::scalar(Value::Num(id)))),
            (Self::Get, RowReply::Row(values)) => Some(Some(Slot::List(List::floats(values)))),
            (Self::Push | Self::Close, RowReply::Unit) => Some(None),
            _ => None,
        }
    }
}
