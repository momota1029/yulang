//! The terminal provider sees the same path bytes or handle number
//! as a user handler. Empty text is reserved for successful EOF.
use super::super::{Kind, RequestKind, Response, Send, Slot, Union};
use crate::{interval::Base, recursive::branch::Value};
use num_bigint::BigInt;
use std::sync::Arc;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum ReadStreamOp {
    Gzip,
    Sra,
    Read,
    Close,
}

#[cfg_attr(
    not(all(feature = "read-streams", not(target_family = "wasm"))),
    expect(dead_code)
)]
pub(crate) enum ReadStreamRequest<'a> {
    Gzip(&'a [Value]),
    Sra(&'a [Value]),
    Read(&'a BigInt),
    Close(&'a BigInt),
}

#[cfg_attr(
    not(all(feature = "read-streams", not(target_family = "wasm"))),
    expect(dead_code)
)]
pub(crate) enum ReadStreamReply {
    Id(usize),
    Text(Arc<str>),
    Unit,
}

impl ReadStreamOp {
    pub(in super::super) fn valid(
        self,
        q: &Send,
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let int = |i| kind(i) == Kind::Scalar && mask(i) == Some(Union::atom(Base::Int));
        let path = |i| kind(i) == Kind::List && mask(i) == Some(Union::atom(Base::Int));
        let text = |i| kind(i) == Kind::Scalar && mask(i) == Some(Union::atom(Base::Str));
        match self {
            Self::Gzip | Self::Sra => q.payload.is_some_and(path) && q.reply.is_some_and(int),
            Self::Read => q.payload.is_some_and(int) && q.reply.is_some_and(text),
            Self::Close => q.payload.is_some_and(int) && q.reply.is_none(),
        }
    }

    pub(in super::super) fn reply(
        self,
        payload: &Slot,
        provider: impl FnOnce(RequestKind<'_>) -> Option<Response>,
    ) -> Option<Option<Slot>> {
        use ReadStreamReply as Reply;
        use ReadStreamRequest as Request;
        let op = match (self, payload) {
            (Self::Gzip, Slot::List(path)) => Request::Gzip(path.slice()),
            (Self::Sra, Slot::List(path)) => Request::Sra(path.slice()),
            (Self::Read | Self::Close, x) => {
                let Value::Num(id) = &x.atom()?.value else {
                    return None;
                };
                if self == Self::Read {
                    Request::Read(id)
                } else {
                    Request::Close(id)
                }
            }
            _ => return None,
        };
        let Response::ReadStream(reply) = provider(RequestKind::ReadStream(op))? else {
            return None;
        };
        match (self, reply) {
            (Self::Gzip | Self::Sra, Reply::Id(id)) => {
                Some(Some(Slot::scalar(Value::Num(id.into()))))
            }
            (Self::Read, Reply::Text(text)) => Some(Some(Slot::scalar(Value::Text(text)))),
            (Self::Close, Reply::Unit) => Some(None),
            _ => None,
        }
    }
}
