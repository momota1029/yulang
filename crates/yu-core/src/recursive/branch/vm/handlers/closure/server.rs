//! Terminal dispatch for finite mock and open loopback listeners.
//! An accept is one suspension. Each event resumes the same suffix with a
//! fresh request. Provider state and already-published outputs stay outside.
use super::super::super::lists::List;
use super::*;
use crate::{interval::Base, recursive::branch::Value};
use num_bigint::BigInt;

impl Send {
    pub(in super::super) fn valid_server(
        &self,
        pc: usize,
        steps: &[Step],
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let scalar = |i, ty| mask(i) == Some(Union::atom(ty)) && kind(i) == Kind::Scalar;
        let int = |i| scalar(i, Base::Int);
        let closure = |i| kind(i) == Kind::Closure;
        match self.host {
            Some(HostOp::NetRaise(_)) => self.reply.is_none(),
            Some(HostOp::Port) => self.payload.is_some_and(int) && self.reply.is_some_and(int),
            Some(HostOp::Accept(tag)) => {
                self.payload.is_some_and(int)
                    && self.reply.is_some_and(closure)
                    && tag < pc
                    && matches!(Closing::recipe(steps, tag),
                        Some([Source::Cell(m), Source::Cell(p), Source::Cell(s)])
                        if int(*m) && mask(*p) == Some(Union::atom(Base::Int))
                        && kind(*p) == Kind::List && int(*s))
            }
            Some(HostOp::Listen(tags) | HostOp::Respond(tags)) => {
                let listen = matches!(self.host, Some(HostOp::Listen(_)));
                self.payload
                    .is_some_and(|i| if listen { int(i) } else { closure(i) })
                    && self.reply.is_some_and(closure)
                    && tags.windows(2).all(|pair| pair[0] < pair[1])
                    && tags.iter().enumerate().all(|(i, &tag)| {
                        tag < pc
                            && match (i, Closing::recipe(steps, tag)) {
                                (0, Some([Source::Cell(v)])) => listen && int(*v),
                                (0, Some([])) => !listen,
                                (1..=3 | 6, Some([Source::Cell(t)])) => scalar(*t, Base::Str),
                                (4 | 5, Some([])) => true,
                                _ => false,
                            }
                    })
            }
            _ => false,
        }
    }
}

type Event = (BigInt, Vec<u8>, BigInt);

enum Pending {
    Queued(std::vec::IntoIter<Event>),
    Listening { listener: BigInt, slot: BigInt },
}

pub(in super::super) struct Suspended {
    next: usize,
    reply: usize,
    tag: usize,
    frames: Saved<Frame>,
    cells: Box<[Slot]>,
    choices: Choices,
    remaining: Pending,
}

fn pack(tag: usize, fields: Vec<Slot>) -> Slot {
    Slot::Closure(Rc::new(Closure {
        tag,
        fields: Fields::Pack(fields.into_boxed_slice()),
    }))
}

fn number(slot: &Slot) -> Option<&BigInt> {
    match &slot.atom()?.value {
        Value::Num(n) => Some(n),
        _ => None,
    }
}

fn request_value(tag: usize, (meta, bytes, slot): Event) -> Slot {
    let data = bytes.into_iter().map(|b| Value::Num(b.into())).collect();
    pack(
        tag,
        vec![
            Slot::scalar(Value::Num(meta)),
            Slot::List(List::leaf(data)),
            Slot::scalar(Value::Num(slot)),
        ],
    )
}

fn failure(tags: [usize; 7], error: Response) -> Option<Slot> {
    match error {
        Response::NetError(i @ (4 | 5), None) => Some(pack(tags[i], vec![])),
        Response::NetError(i @ (1..=3 | 6), Some(message)) => {
            Some(pack(tags[i], vec![Slot::scalar(Value::Text(message))]))
        }
        _ => None,
    }
}

impl Runtime<'_> {
    pub(in super::super) fn server(
        &mut self,
        request: &Request,
        steps: &[Step],
        cells: &mut [Slot],
        choices: &mut Choices,
        publish: &mut impl FnMut(Option<usize>, &Value) -> Option<()>,
    ) -> Option<usize> {
        let q = request.operation(steps)?;
        let payload = request.payload.as_ref();
        let next = request.send + 1;
        let answer = match q.host? {
            HostOp::NetRaise(label) => {
                (self.provider)(request.send, RequestKind::NetRaise(label));
                return None;
            }
            HostOp::Listen(tags) => {
                let port = number(payload?)?;
                match (self.provider)(request.send, RequestKind::Listen(port))? {
                    Response::Listen(id) => pack(tags[0], vec![Slot::scalar(Value::Num(id))]),
                    error => failure(tags, error)?,
                }
            }
            HostOp::Port => {
                let id = number(payload?)?;
                let Response::Port(port) = (self.provider)(request.send, RequestKind::Port(id))?
                else {
                    return None;
                };
                Slot::scalar(Value::Num(port))
            }
            HostOp::Respond(tags) => {
                let Slot::Closure(packet) = payload? else {
                    return None;
                };
                let [handle, Slot::List(data)] = packet.fields.as_ref() else {
                    return None;
                };
                let send = RequestKind::Respond {
                    slot: number(handle)?,
                    payload: data.slice(),
                };
                match (self.provider)(request.send, send)? {
                    Response::Respond(text) => {
                        if let Some(text) = text {
                            publish(None, &Value::Text(text))?;
                        }
                        pack(tags[0], vec![])
                    }
                    error => failure(tags, error)?,
                }
            }
            HostOp::Accept(tag) => {
                let id = number(payload?)?;
                let (first, more) = match (self.provider)(request.send, RequestKind::Accept(id))? {
                    Response::Accept(events) => {
                        let mut remaining = events.into_iter();
                        let Some(first) = remaining.next() else {
                            // Drop this suffix. Older siblings can still run.
                            self.frames = Stack::default();
                            *choices = Choices::default();
                            return Some(steps.len());
                        };
                        (
                            first,
                            (remaining.len() != 0).then_some(Pending::Queued(remaining)),
                        )
                    }
                    Response::Connection(meta, bytes, slot) => {
                        let pending = Pending::Listening {
                            listener: id.clone(),
                            slot: slot.clone(),
                        };
                        ((meta, bytes, slot), Some(pending))
                    }
                    _ => return None,
                };
                if let Some(remaining) = more {
                    // Dispatch already restored the windows skipped during
                    // lookup, including any detached body registers.
                    self.events.push(Suspended {
                        next,
                        reply: q.reply?,
                        tag,
                        frames: request.above.clone(),
                        cells: cells.to_vec().into_boxed_slice(),
                        choices: choices.fork(cells),
                        remaining,
                    });
                }
                request_value(tag, first)
            }
            _ => return None,
        };
        put(q.reply, Some(answer), cells, choices)?;
        Some(next)
    }

    // The VM calls this only at a normal branch exit. An abort or timeout
    // drops all outstanding work with the runtime.
    pub(in super::super::super) fn resume_event(
        &mut self,
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<Option<usize>> {
        let Some(saved) = self.events.last_mut() else {
            return Some(None);
        };
        let (event, done) = match &mut saved.remaining {
            Pending::Queued(events) => (events.next()?, events.len() == 0),
            Pending::Listening { listener, slot } => {
                let request = RequestKind::NextConnection {
                    listener,
                    previous: slot,
                };
                let Response::Connection(meta, bytes, next) =
                    (self.provider)(saved.next - 1, request)?
                else {
                    return None;
                };
                *slot = next.clone();
                ((meta, bytes, next), false)
            }
        };
        let answer = request_value(saved.tag, event);
        let next = saved.next;
        self.frames.restore(&saved.frames);
        cells.clone_from_slice(&saved.cells);
        *choices = saved.choices.fork(&saved.cells);
        put(Some(saved.reply), Some(answer), cells, choices)?;
        if done {
            self.events.pop();
        }
        Some(Some(next))
    }
}

#[cfg(test)]
mod tests;
