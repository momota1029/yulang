//! A single result packet for each synchronous host operation. The
//! checked tags describe the reply, including the absent option case.
use super::super::super::lists::List;
use super::*;
use crate::{interval::Base, recursive::branch::Value};

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
pub(crate) enum SystemOp {
    Process,
    Http,
    Environment,
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) struct SystemTags {
    pub success: usize,
    pub absent: Option<usize>,
    pub failure: usize,
}

#[cfg_attr(target_family = "wasm", expect(dead_code))]
pub(crate) enum SystemRequest<'a> {
    Process(&'a str, &'a [Value]),
    Http {
        post: bool,
        url: &'a str,
        names: &'a [Value],
        lengths: &'a [Value],
        values: &'a [Value],
        body: &'a [Value],
        limits: [&'a Value; 3],
    },
    Environment(&'a str),
}

#[cfg_attr(target_family = "wasm", expect(dead_code))]
pub(crate) enum SystemReply {
    Http {
        status: u16,
        headers: Vec<(String, Vec<u8>)>,
        body: Vec<u8>,
    },
    OptionalText(Option<String>),
    Process {
        code: Option<i32>,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
    },
}

impl SystemOp {
    pub(crate) fn error(self) -> &'static str {
        match self {
            Self::Process => "std::io::process::process_err",
            Self::Http => "std::io::http::http_err",
            Self::Environment => "std::io::env::env_err",
        }
    }

    pub(in super::super) fn valid(
        self,
        q: &Send,
        tags: SystemTags,
        pc: usize,
        steps: &[Step],
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let part = |i, ty, base| kind(i) == ty && mask(i) == Some(Union::atom(base));
        let bytes = |i| part(i, Kind::List, Base::Int);
        let recipe = |tag| Closing::recipe(steps, tag);
        if !q.reply.is_some_and(|i| kind(i) == Kind::Closure)
            || tags.success >= tags.failure
            || tags.failure >= pc
            || !matches!(recipe(tags.failure), Some([Source::Cell(t)]) if part(*t, Kind::Scalar, Base::Str))
            || tags
                .absent
                .is_some_and(|none| none <= tags.success || none >= tags.failure)
        {
            return false;
        }
        match self {
            Self::Environment => {
                q.payload.is_some_and(|i| part(i, Kind::Scalar, Base::Str))
                    && matches!(recipe(tags.success), Some([Source::Cell(t)]) if part(*t, Kind::Scalar, Base::Str))
                    && matches!(tags.absent.and_then(recipe), Some([]))
            }
            Self::Http => {
                q.payload.is_some_and(|i| kind(i) == Kind::Closure)
                    && tags.absent.is_none()
                    && matches!(recipe(tags.success),
                        Some([Source::Cell(body), Source::Cell(names), Source::Cell(lengths),
                              Source::Cell(values), Source::Cell(status)])
                        if bytes(*body) && part(*names, Kind::List, Base::Str)
                            && bytes(*lengths) && bytes(*values)
                            && part(*status, Kind::Scalar, Base::Int))
            }
            Self::Process => {
                q.payload.is_some_and(|i| kind(i) == Kind::Closure)
                    && matches!(recipe(tags.success),
                    Some([Source::Cell(n), Source::Cell(e), Source::Cell(o)])
                        if part(*n, Kind::Scalar, Base::Int) && bytes(*e) && bytes(*o))
                    && matches!(tags.absent.and_then(recipe),
                    Some([Source::Cell(e), Source::Cell(o)]) if bytes(*e) && bytes(*o))
            }
        }
    }

    pub(in super::super) fn reply(
        self,
        tags: SystemTags,
        payload: Option<&Slot>,
        provider: impl FnOnce(RequestKind<'_>) -> Option<Response>,
    ) -> Option<Slot> {
        let request = match self {
            Self::Environment => {
                let Value::Text(key) = &payload?.atom()?.value else {
                    return None;
                };
                SystemRequest::Environment(key)
            }
            Self::Http => {
                let Slot::Closure(packet) = payload? else {
                    return None;
                };
                let [
                    post,
                    url,
                    Slot::List(names),
                    Slot::List(lengths),
                    Slot::List(values),
                    Slot::List(body),
                    timeout,
                    body_limit,
                    header_limit,
                ] = packet.fields.as_ref()
                else {
                    return None;
                };
                let Value::Bit(post) = &post.atom()?.value else {
                    return None;
                };
                let Value::Text(url) = &url.atom()?.value else {
                    return None;
                };
                SystemRequest::Http {
                    post: *post,
                    url,
                    names: names.slice(),
                    lengths: lengths.slice(),
                    values: values.slice(),
                    body: body.slice(),
                    limits: [
                        &timeout.atom()?.value,
                        &body_limit.atom()?.value,
                        &header_limit.atom()?.value,
                    ],
                }
            }
            Self::Process => {
                let Slot::Closure(packet) = payload? else {
                    return None;
                };
                let [program, Slot::List(args)] = packet.fields.as_ref() else {
                    return None;
                };
                let Value::Text(executable) = &program.atom()?.value else {
                    return None;
                };
                SystemRequest::Process(executable, args.slice())
            }
        };
        let Response::System(reply) = provider(RequestKind::System(request))? else {
            return None;
        };
        let (tag, fields) = match (self, reply) {
            (_, Err(why)) => (tags.failure, vec![Slot::scalar(Value::Text(why))]),
            (
                Self::Http,
                Ok(SystemReply::Http {
                    status,
                    headers,
                    body,
                }),
            ) => {
                // Fields are sorted by name. Header values use the same
                // length and octet columns as ordinary lists of bytes.
                let mut names = Vec::with_capacity(headers.len());
                let mut lengths = Vec::with_capacity(headers.len());
                let mut values = Vec::new();
                for (name, value) in headers {
                    names.push(Value::Text(name.into()));
                    lengths.push(Value::Num(value.len().into()));
                    values.extend(value);
                }
                (
                    tags.success,
                    vec![
                        bytes(body),
                        Slot::List(List::leaf(names)),
                        Slot::List(List::leaf(lengths)),
                        bytes(values),
                        Slot::scalar(Value::Num(status.into())),
                    ],
                )
            }
            (Self::Environment, Ok(SystemReply::OptionalText(text))) => match text {
                Some(s) => (tags.success, vec![Slot::scalar(Value::Text(s.into()))]),
                None => (tags.absent?, vec![]),
            },
            (
                Self::Process,
                Ok(SystemReply::Process {
                    code,
                    stdout,
                    stderr,
                }),
            ) => {
                let mut fields = Vec::with_capacity(3);
                let tag = if let Some(code) = code {
                    fields.push(Slot::scalar(Value::Num(code.into())));
                    tags.success
                } else {
                    tags.absent?
                };
                // The record layout is in field order: code, stderr, stdout.
                fields.push(bytes(stderr));
                fields.push(bytes(stdout));
                (tag, fields)
            }
            _ => return None,
        };
        Some(Slot::Closure(Rc::new(Closure {
            tag,
            fields: Fields::Pack(fields.into_boxed_slice()),
        })))
    }
}

fn bytes(data: Vec<u8>) -> Slot {
    Slot::List(List::leaf(
        data.into_iter().map(|b| Value::Num(b.into())).collect(),
    ))
}
