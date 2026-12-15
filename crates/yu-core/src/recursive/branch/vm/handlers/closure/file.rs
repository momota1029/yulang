//! Only an unhandled file request reaches the provider. Both providers
//! and user handlers return a closure with a declared result layout.
use super::*;
use crate::{interval::Base, recursive::branch::Value};

impl FileOp {
    pub(in super::super) fn valid(
        self,
        tags: [usize; 5],
        pc: usize,
        steps: &[Step],
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let text = |i| kind(i) == Kind::Scalar && mask(i) == Some(Union::atom(Base::Str));
        let path = |i| kind(i) == Kind::List && mask(i) == Some(Union::atom(Base::Int));
        tags.windows(2).all(|pair| pair[0] < pair[1])
            && tags.iter().enumerate().all(|(idx, &tag)| {
                tag < pc
                    && match (idx, Closing::recipe(steps, tag)) {
                        (0, Some([])) => self == FileOp::Store,
                        (0, Some([Source::Cell(s)])) => self == FileOp::Load && text(*s),
                        (1..=3, Some([Source::Cell(p)])) => path(*p),
                        (4, Some([Source::Cell(p), Source::Cell(s)])) => path(*p) && text(*s),
                        _ => false,
                    }
            })
    }

    pub(in super::super) fn reply(
        self,
        tags: [usize; 5],
        payload: &Slot,
        provider: impl FnOnce(RequestKind<'_>) -> Option<Response>,
    ) -> Option<Slot> {
        let (path, text) = match (self, payload) {
            (Self::Load, Slot::List(_)) => (payload, None),
            (Self::Store, Slot::Closure(packet)) => {
                let [path, contents] = packet.fields.as_ref() else {
                    return None;
                };
                let Value::Text(text) = &contents.atom()?.value else {
                    return None;
                };
                (path, Some(text.as_ref()))
            }
            _ => return None,
        };
        let Slot::List(bytes) = path else { return None };
        let Response::File(result) = provider(RequestKind::File {
            path: bytes.slice(),
            text,
        })?
        else {
            return None;
        };
        use std::io::ErrorKind;
        let (i, fields) = match result {
            Ok(Some(s)) if self == Self::Load => (0, vec![Slot::scalar(Value::Text(s))]),
            Ok(None) if self == Self::Store => (0, vec![]),
            Ok(_) => return None,
            Err(e) => match e.kind() {
                ErrorKind::NotFound => (1, vec![path.clone()]),
                ErrorKind::PermissionDenied => (2, vec![path.clone()]),
                ErrorKind::InvalidInput | ErrorKind::InvalidData => (3, vec![path.clone()]),
                _ => (
                    4,
                    vec![
                        path.clone(),
                        Slot::scalar(Value::Text(e.to_string().into())),
                    ],
                ),
            },
        };
        Some(Slot::Closure(Rc::new(Closure {
            tag: tags[i],
            fields: fields.into_boxed_slice(),
        })))
    }
}
