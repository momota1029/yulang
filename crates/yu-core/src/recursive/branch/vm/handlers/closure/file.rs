//! Only an unhandled file request reaches the provider. Both providers
//! and user handlers return the declared scalar, unit or result layout.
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
                        (0, Some([])) => {
                            matches!(self, Self::Store | Self::AmbientTouch | Self::WriteAt)
                        }
                        (
                            0,
                            Some(
                                [
                                    Source::Cell(s),
                                    Source::Cell(a),
                                    Source::Cell(flag),
                                    Source::Cell(b),
                                ],
                            ),
                        ) => {
                            self == Self::ReadAt
                                && text(*s)
                                && [*a, *b].into_iter().all(|i| {
                                    kind(i) == Kind::Scalar
                                        && mask(i) == Some(Union::atom(Base::Int))
                                })
                                && kind(*flag) == Kind::Scalar
                                && mask(*flag) == Some(Union::atom(Base::Bool))
                        }
                        (0, Some([Source::Cell(s), Source::Cell(pos)])) => {
                            self == Self::ReadChunk
                                && text(*s)
                                && kind(*pos) == Kind::Scalar
                                && mask(*pos) == Some(Union::atom(Base::Int))
                        }
                        (0, Some([Source::Cell(s)])) => self == FileOp::Load && text(*s),
                        (1..=3, Some([Source::Cell(p)])) => path(*p),
                        (4, Some([Source::Cell(p), Source::Cell(s)])) => path(*p) && text(*s),
                        _ => false,
                    }
            })
    }

    pub(in super::super) fn reply(
        self,
        tags: Option<[usize; 5]>,
        payload: &Slot,
        provider: impl FnOnce(RequestKind<'_>) -> Option<Response>,
    ) -> Option<Option<Slot>> {
        let mut range = None;
        let mut chunk = None;
        let (path, text) = match (self, payload) {
            (Self::Load | Self::AmbientGet | Self::AmbientTouch, Slot::List(_)) => (payload, None),
            (Self::ReadChunk, Slot::Closure(packet)) => {
                let [path, start, size] = packet.fields.as_ref() else {
                    return None;
                };
                let (Value::Num(start), Value::Num(size)) =
                    (&start.atom()?.value, &size.atom()?.value)
                else {
                    return None;
                };
                chunk = Some((start, size));
                (path, None)
            }
            (Self::ReadAt | Self::WriteAt, Slot::Closure(packet)) => {
                let [path, a, flag, b, tail @ ..] = packet.fields.as_ref() else {
                    return None;
                };
                if !matches!(
                    (&a.atom()?.value, &flag.atom()?.value, &b.atom()?.value),
                    (Value::Num(_), Value::Bit(_), Value::Num(_))
                ) {
                    return None;
                }
                range = Some([a, flag, b]);
                let text = match (self, tail) {
                    (Self::ReadAt, []) => None,
                    (Self::WriteAt, [value]) => {
                        let Value::Text(s) = &value.atom()?.value else {
                            return None;
                        };
                        Some(s.as_ref())
                    }
                    _ => return None,
                };
                (path, text)
            }
            (Self::Store | Self::AmbientSet, Slot::Closure(packet)) => {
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
        let request = match chunk {
            Some((start, size)) => RequestKind::ReadChunk {
                path: bytes.slice(),
                start,
                size,
            },
            None => RequestKind::File {
                op: self,
                path: bytes.slice(),
                text,
            },
        };
        let Response::File(result) = provider(request)? else {
            return None;
        };
        use std::io::ErrorKind;
        let (i, fields) = match result {
            Ok(Some(s)) if self == Self::ReadChunk => {
                let next = chunk?.0 + s.len();
                (
                    0,
                    vec![Slot::scalar(Value::Text(s)), Slot::scalar(Value::Num(next))],
                )
            }
            Ok(Some(s)) if self == Self::ReadAt => {
                let [a, flag, b] = range?;
                (
                    0,
                    vec![
                        Slot::scalar(Value::Text(s)),
                        a.clone(),
                        flag.clone(),
                        b.clone(),
                    ],
                )
            }
            Ok(Some(s)) if self == Self::Load => (0, vec![Slot::scalar(Value::Text(s))]),
            Ok(None) if matches!(self, Self::Store | Self::AmbientTouch | Self::WriteAt) => {
                (0, vec![])
            }
            Ok(Some(s)) if self == Self::AmbientGet => {
                return Some(Some(Slot::scalar(Value::Text(s))));
            }
            Ok(None) if self == Self::AmbientSet => return Some(None),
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
        Some(Some(Slot::Closure(Rc::new(Closure {
            tag: tags?[i],
            fields: Fields::Pack(fields.into_boxed_slice()),
        }))))
    }
}

impl MetaTags {
    pub(in super::super) fn valid(
        self,
        pc: usize,
        steps: &[Step],
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let scalar = |i, base| kind(i) == Kind::Scalar && mask(i) == Some(Union::atom(base));
        let [nil, just] = self.modified;
        self.record < pc
            && self.kinds.windows(2).all(|w| w[0] < w[1])
            && self
                .kinds
                .into_iter()
                .all(|tag| tag < nil && matches!(Closing::recipe(steps, tag), Some([])))
            && nil < just
            && just < self.record
            && matches!(Closing::recipe(steps, nil), Some([]))
            && matches!(Closing::recipe(steps,just),Some([Source::Cell(n)]) if scalar(*n,Base::Int))
            && matches!(Closing::recipe(steps,self.record),
            Some([Source::Cell(k),Source::Cell(m),Source::Cell(r),Source::Cell(s)]) if
                kind(*k)==Kind::Closure && kind(*m)==Kind::Closure && scalar(*r,Base::Bool) && scalar(*s,Base::Int))
    }

    pub(in super::super) fn reply(self, response: Response) -> Option<Slot> {
        let Response::Metadata {
            kind,
            size,
            readonly,
            modified,
        } = response
        else {
            return None;
        };
        let pack = |tag, fields: Vec<Slot>| {
            Slot::Closure(Rc::new(Closure {
                tag,
                fields: Fields::Pack(fields.into_boxed_slice()),
            }))
        };
        let kind = pack(self.kinds[kind as usize], vec![]);
        let time = match modified {
            None => pack(self.modified[0], vec![]),
            Some(n) => pack(self.modified[1], vec![Slot::scalar(Value::Num(n))]),
        };
        // Closed records are captured in field name order.
        Some(pack(
            self.record,
            vec![
                kind,
                time,
                Slot::scalar(Value::Bit(readonly)),
                Slot::scalar(Value::Num(size.into())),
            ],
        ))
    }
}
