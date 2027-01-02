//! §5.2–5.5. Delimiters are control frames in the ordinary script VM.
//! Each cut retains the unmatched inner windows, but never the matching
//! active delimiter. A new return address replaces it on each resume.
use super::{Slot, Step, choices::Choices};
use crate::{
    effect::stack::{Saved, Stack},
    recursive::branch::Union,
};
use std::{
    ops::Range,
    rc::{Rc, Weak},
    sync::Arc,
};

pub(crate) use closure::float_rows::{RowOp, RowReply, RowRequest};
pub(crate) use closure::hdf5::{Hdf5Op, Hdf5Reply, Hdf5Request};
pub(crate) use closure::json::JsonCall;
pub(crate) use closure::read_stream::{ReadStreamOp, ReadStreamReply, ReadStreamRequest};
pub(crate) use closure::system::{SystemOp, SystemReply, SystemRequest, SystemTags};
mod arguments;
pub(crate) use arguments::Arguments;
mod call;
mod context;
mod dispatch;
mod evidence;
pub(crate) use context::After;
pub(super) use evidence::Candidates;
mod locals;
#[cfg(test)]
pub(crate) mod observations;
use locals::Locals;
pub(super) use locals::Watch;
mod registers;
mod reply;
#[cfg(test)]
mod signed;
pub(crate) mod visibility;
pub(crate) use call::Call;
mod queue;
pub(crate) use queue::ListStep;
pub(super) use queue::Queue;
mod closure;
pub(super) use closure::Closure;
pub(crate) use closure::{Closing, Kind, Source};

#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Op {
    Closing(Closing),
    List(ListStep),
    Enter(Code),
    // Declaration of a shared procedure. Only an explicit invocation
    // enters the body. Ordinary fall-through skips the definition.
    Procedure(Code),
    Invoke(Call),
    Perform(Send),
    Yield(usize),
    Pass(usize),
    // Install the target of a wrapped resume before its answer is evaluated.
    BeginReply {
        end: usize,
        passage: Option<Arc<Passage>>,
    },
    Resume {
        owner: usize,
        source: Option<usize>,
        // New delimiters around this shot, including procedure probes.
        between: Arc<[Intervening]>,
        hidden: Arc<[(usize, usize)]>,
        answer: Option<usize>,
        dest: Option<usize>,
        wrap: bool,
        // End of a pure block to run on the raw return, before the
        // value clause. The installed call itself returns past it.
        after: Option<After>,
        args: Box<[usize]>,
    },
    Finish {
        owner: usize,
        result: Option<usize>,
    },
}

/// A missing port carries unit. Scalar transfers are checked against
/// inferred register masks before the image becomes executable.
#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Code {
    #[cfg_attr(
        all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
        serde(skip)
    )]
    pub(crate) collect: Option<Box<super::sum::Collect>>,
    pub snapshot: bool,
    pub first: usize,
    pub body_end: usize,
    // The arm window begins with one slot per state argument leaf.
    // An action snapshot stops before these slots. A non-tail caller
    // saves them with the rest of its arm.
    pub initial: Box<[Option<usize>]>,
    pub limit: usize,
    pub extent: usize,
    pub value: Option<usize>,
    pub out: Option<usize>,
    pub after: usize,
    pub clauses: Vec<Clause>,
}

#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Clause {
    pub operation: usize,
    pub payload: Option<usize>,
    pub entry: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum ArgSource {
    Program,
    Typeset,
    Destination,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum ShapeOp {
    Recall,
    Remember,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum HostOp {
    Write,
    Window,
    Resource,
    Shape(ShapeOp),
    Arguments(ArgSource),
    Rows(RowOp),
    Hdf5(Hdf5Op, Option<usize>),
    ReadStream(ReadStreamOp),
    System(SystemOp, SystemTags),
    SystemRaise(SystemOp),
    Clock,
    Listen([usize; 7]),
    Port,
    Accept(usize),
    Respond([usize; 7]),
    NetRaise(&'static str),
    File(FileOp, Option<[usize; 5]>),
    Metadata(MetaTags),
    Raise(&'static str),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum FileOp {
    ReadChunk,
    ReadAt,
    WriteAt,
    Load,
    Store,
    AmbientTouch,
    AmbientGet,
    AmbientSet,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct MetaTags {
    pub record: usize,
    pub kinds: [usize; 6],
    pub modified: [usize; 2],
}

pub(crate) enum FileKind {
    Missing,
    Denied,
    File,
    Dir,
    Symlink,
    Other,
}

impl FileKind {
    pub(crate) const ALL: [(Self, &'static str); 6] = [
        (Self::Missing, "missing"),
        (Self::Denied, "denied"),
        (Self::File, "file"),
        (Self::Dir, "dir"),
        (Self::Symlink, "symlink"),
        (Self::Other, "other"),
    ];
}

pub(crate) const IO_ERRORS: [&str; 4] = ["not_found", "denied", "invalid_path", "failed"];

// Zero-based index into IO_ERRORS, followed by the additional
// payload of 'failed'. Both execution representations use this order.
pub(crate) fn file_error(error: std::io::Error) -> (usize, Option<Arc<str>>) {
    use std::io::ErrorKind;
    match error.kind() {
        ErrorKind::NotFound => (0, None),
        ErrorKind::PermissionDenied => (1, None),
        ErrorKind::InvalidInput | ErrorKind::InvalidData => (2, None),
        _ => (3, Some(error.to_string().into())),
    }
}

pub(crate) enum RequestKind<'a> {
    Rows(RowRequest<'a>),
    Hdf5(Hdf5Request<'a>),
    ReadStream(ReadStreamRequest<'a>),
    System(SystemRequest<'a>),
    SystemRaise(SystemOp, &'a str),
    Window(&'a str),
    Resource(&'a str),
    Shape(ShapeOp, &'a str),
    Arguments(ArgSource),
    Clock,
    Listen(&'a num_bigint::BigInt),
    Port(&'a num_bigint::BigInt),
    Accept(&'a num_bigint::BigInt),
    #[cfg_attr(target_family = "wasm", expect(dead_code))]
    NextConnection {
        listener: &'a num_bigint::BigInt,
        previous: &'a num_bigint::BigInt,
    },
    Respond {
        slot: &'a num_bigint::BigInt,
        payload: &'a [super::Value],
    },
    NetRaise(&'static str),
    Metadata(&'a [super::Value]),
    ReadChunk {
        path: &'a [super::Value],
        start: &'a num_bigint::BigInt,
        size: &'a num_bigint::BigInt,
    },
    File {
        op: FileOp,
        path: &'a [super::Value],
        text: Option<&'a str>,
    },
    Raise(&'static str),
}
pub(crate) enum Response {
    #[cfg_attr(target_family = "wasm", expect(dead_code))]
    Rows(RowReply),
    #[cfg_attr(
        not(all(feature = "hdf5-system", not(target_family = "wasm"))),
        expect(dead_code)
    )]
    Hdf5(Hdf5Reply),
    #[cfg_attr(
        not(all(feature = "read-streams", not(target_family = "wasm"))),
        expect(dead_code)
    )]
    ReadStream(ReadStreamReply),
    #[cfg_attr(target_family = "wasm", expect(dead_code))]
    System(Result<SystemReply, Arc<str>>),
    #[cfg_attr(target_family = "wasm", expect(dead_code))]
    Window(Arc<str>),
    Resource(Arc<str>),
    Shape(Arc<str>),
    Arguments(Arguments),
    Clock(num_bigint::BigInt),
    Listen(num_bigint::BigInt),
    Port(num_bigint::BigInt),
    // One answer per host event, in order: metadata, bytes, reply slot.
    Accept(Vec<(num_bigint::BigInt, Vec<u8>, num_bigint::BigInt)>),
    // One completed connection. The provider stays open across resumes.
    #[cfg_attr(target_family = "wasm", expect(dead_code))]
    Connection(num_bigint::BigInt, Vec<u8>, num_bigint::BigInt),
    Respond(Option<Arc<str>>),
    // Error indices are 1..=6 in the order of net_err constructors.
    NetError(usize, Option<Arc<str>>),
    // Wasm compiles the same VM and supports user handlers, but has
    // no native provider that can construct these file responses.
    #[cfg_attr(target_arch = "wasm32", expect(dead_code))]
    Metadata {
        kind: FileKind,
        size: u64,
        readonly: bool,
        modified: Option<num_bigint::BigInt>,
    },
    #[cfg_attr(target_arch = "wasm32", expect(dead_code))]
    File(std::io::Result<Option<Arc<str>>>),
}
type Provider<'a> = dyn FnMut(usize, RequestKind<'_>) -> Option<Response> + 'a;

// An additional delimiter surrounding a bare resume. Parameter
// identities are compiler-local and never interpreted as code offsets.
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Intervening {
    pub handler: usize,
    pub scopes: Arc<[usize]>,
}

// The reply of a reinstallation is work of the arm, placed inside the
// parameter of the new handler. It crosses a parameter identity of its
// own on the way in, and leaves it again at the call it belongs to.
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Passage {
    pub at: usize,
    pub hidden: Arc<[(usize, usize)]>,
    // The delimiters around that call as the arm itself sees them,
    // starting with the handler of the arm.
    pub outside: Arc<[Intervening]>,
}

impl Intervening {
    pub(crate) fn blocks(&self, protected: &[usize]) -> bool {
        // Restrictions without a lexical parameter (e.g. a procedure
        // probe) continue to cover the entire intervening interval.
        visibility::block(protected.is_empty(), || {
            protected.iter().any(|at| self.scopes.contains(at))
        })
    }
}

#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Send {
    #[cfg_attr(
        all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
        serde(skip)
    )]
    pub(crate) evidence: Option<evidence::Evidence>,
    #[cfg(test)]
    pub origin: Option<Arc<str>>,
    pub protected: Arc<[usize]>,
    pub installations: Arc<[(usize, usize, u64)]>,
    pub operation: usize,
    #[cfg_attr(
        all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
        serde(with = "print_host")
    )]
    pub host: Option<HostOp>,
    pub payload: Option<usize>,
    pub reply: Option<usize>,
    pub hidden: Arc<[usize]>,
}

fn table(steps: &[Step], id: usize) -> Option<&Code> {
    let Step::Handler(op) = steps.get(id)? else {
        return None;
    };
    let (Op::Enter(code) | Op::Procedure(code)) = op.as_ref() else {
        return None;
    };
    Some(code)
}

impl Code {
    fn install(
        &self,
        args: impl Iterator<Item = Option<usize>>,
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<()> {
        // ScriptHandlerState.staged. Image validation keeps sources
        // disjoint, so a swap needs no runtime scratch vector.
        for (n, src) in args.enumerate() {
            let value = match src {
                Some(i) => cells.get(i)?.clone(),
                None => Slot::Queue(Queue::default()),
            };
            put(Some(self.body_end + n), Some(value), cells, choices)?;
        }
        Some(())
    }

    // ScriptHandler.elide. Every path to a tail transfer must leave the
    // suspended region unchanged. A forward guard can skip ordinary work
    // (e.g. emitting a line) but cannot skip a transfer or an exit.
    pub(crate) fn tail_only(&self, owner: usize, steps: &[Step]) -> bool {
        let outside = |i| !(self.first..self.body_end).contains(&i);
        if !self.clauses.iter().all(|a| a.payload.is_none_or(outside)) {
            return false;
        }
        let Some(start) = self.clauses.iter().map(|a| a.entry).min() else {
            return true;
        };
        // All paths are subsequences of this scan. Track the furthest
        // forward edge so nested guards still take a single linear pass.
        // Leave the second frozen range of late callbacks on the snapshot path.
        let mut target_end = 0;
        for (i, step) in steps.iter().enumerate().take(self.after).skip(start) {
            match step {
                Step::Unless { target, .. } | Step::Jump(target)
                    if self.limit == self.extent && i < *target && *target < self.after =>
                {
                    target_end = target_end.max(*target);
                }
                Step::Eval(i) if outside(*i) => (),
                Step::EvalRange { start, end } if *end <= self.first || *start >= self.body_end => {
                    ()
                }
                Step::Set { to, .. } if outside(*to) => (),
                Step::Match { result, .. } if *result >= self.body_end => (),
                Step::Handler(control) if i >= target_end => match control.as_ref() {
                    Op::Finish { owner: id, .. } if *id == owner => (),
                    Op::Resume {
                        owner: id,
                        wrap: true,
                        after: None,
                        dest,
                        ..
                    } if *id == owner && Op::finishes(steps, i + 1, owner, *dest) => {}
                    _ => return false,
                },
                _ => return false,
            }
        }
        true
    }
}

impl Op {
    fn finishes(steps: &[Step], next: usize, owner: usize, dest: Option<usize>) -> bool {
        matches!(steps.get(next), Some(Step::Handler(op))
            if matches!(op.as_ref(), Self::Finish { owner: id, result }
                if *id == owner && *result == dest))
    }

    pub(super) fn valid(
        &self,
        pc: usize,
        steps: &[Step],
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let port = |i: Option<usize>| i.is_none_or(|s| mask(s).is_some());
        let transfer = |src, dst| match (src, dst) {
            (Some(x), Some(y)) => {
                kind(x) == kind(y) && mask(x).zip(mask(y)).is_some_and(|(a, b)| a.subset(b))
            }
            (None, None) => true,
            _ => false,
        };
        let scope = |id| table(steps, id).filter(|h| id < pc && pc < h.after);
        match self {
            Self::Closing(op) => op.valid(pc, steps, mask, kind),
            Self::List(op) => op.valid(pc, steps, mask, kind),
            Self::Enter(h) | Self::Procedure(h) => {
                (!matches!(self, Self::Procedure(_))
                    || (h.snapshot
                        && h.clauses.is_empty()
                        && h.body_end == h.extent
                        && h.value.is_some_and(|v| (h.first..h.body_end).contains(&v))))
                    && pc < h.after
                    && h.after <= steps.len()
                    && h.first <= h.body_end
                    && h.body_end <= h.limit
                    && h.initial.len() <= h.limit - h.body_end
                    && h.initial.iter().enumerate().all(|(n, &src)| match src {
                        Some(i) => i < h.first && transfer(src, Some(h.body_end + n)),
                        None => {
                            matches!(kind(h.body_end+n),Kind::Queue(id,_) if id==pc) && h.snapshot
                        }
                    })
                    && h.limit <= h.extent
                    && (h.extent == 0 || mask(h.extent - 1).is_some())
                    && (h.snapshot || h.tail_only(pc, steps))
                    && port(h.value)
                    && port(h.out)
                    && h.clauses
                        .iter()
                        .all(|a| pc < a.entry && a.entry < h.after && port(a.payload))
            }
            Self::Invoke(call) => {
                let shared = matches!(
                    steps.get(call.owner),
                    Some(Step::Handler(op)) if matches!(op.as_ref(), Self::Procedure(_))
                );
                let target = if shared {
                    table(steps, call.owner)
                } else {
                    scope(call.owner)
                };
                target.is_some_and(|h| {
                    call.valid(h, transfer, shared && !(call.owner < pc && pc < h.after))
                }) && call
                    .between
                    .iter()
                    .all(|&id| call.owner < id && scope(id).is_some())
            }
            Self::Perform(q) => {
                let installed = q.installations.iter().all(|&(owner, slot, _)| {
                    // A pure tail loop retains the entry probe as a
                    // fall-through jump. It has no saved callers to visit.
                    (scope(owner).is_some()
                        || (owner < pc
                            && matches!(steps.get(owner), Some(Step::Jump(next)) if *next == owner + 1)))
                        && mask(slot).is_some()
                        && kind(slot) == Kind::Closure
                });
                port(q.payload)
                    && port(q.reply)
                    && installed
                    && match q.host {
                        None => true,
                        Some(HostOp::Write) => {
                            q.reply.is_none()
                                && q.payload.is_some_and(|i| {
                                    kind(i) == Kind::Scalar
                                        && mask(i).is_some_and(|m| {
                                            m.subset(Union::atom(crate::interval::Base::Str))
                                        })
                                })
                        }
                        Some(HostOp::Raise(_)) => q.reply.is_none() && q.payload.is_some(),
                        Some(
                            HostOp::Listen(_)
                            | HostOp::Port
                            | HostOp::Accept(_)
                            | HostOp::Respond(_)
                            | HostOp::NetRaise(_),
                        ) => q.valid_server(pc, steps, mask, kind),
                        Some(HostOp::Metadata(tags)) => {
                            q.payload.is_some_and(|i| {
                                kind(i) == Kind::List
                                    && mask(i) == Some(Union::atom(crate::interval::Base::Int))
                            }) && q.reply.is_some_and(|i| kind(i) == Kind::Closure)
                                && tags.valid(pc, steps, mask, kind)
                        }
                        Some(HostOp::File(op, tags)) => {
                            q.payload.is_some_and(|i| match op {
                                FileOp::Store
                                | FileOp::AmbientSet
                                | FileOp::ReadChunk
                                | FileOp::ReadAt
                                | FileOp::WriteAt => kind(i) == Kind::Closure,
                                _ => {
                                    kind(i) == Kind::List
                                        && mask(i) == Some(Union::atom(crate::interval::Base::Int))
                                }
                            }) && match (op, tags) {
                                (FileOp::AmbientGet, None) => q.reply.is_some_and(|i| {
                                    kind(i) == Kind::Scalar
                                        && mask(i) == Some(Union::atom(crate::interval::Base::Str))
                                }),
                                (FileOp::AmbientSet, None) => q.reply.is_none(),
                                (
                                    FileOp::Load
                                    | FileOp::Store
                                    | FileOp::AmbientTouch
                                    | FileOp::ReadChunk
                                    | FileOp::ReadAt
                                    | FileOp::WriteAt,
                                    Some(tags),
                                ) => {
                                    q.reply.is_some_and(|i| kind(i) == Kind::Closure)
                                        && op.valid(tags, pc, steps, mask, kind)
                                }
                                _ => false,
                            }
                        }
                        Some(HostOp::Window | HostOp::Resource | HostOp::Shape(_)) => {
                            let text = |i| {
                                kind(i) == Kind::Scalar
                                    && mask(i) == Some(Union::atom(crate::interval::Base::Str))
                            };
                            q.payload.is_some_and(text) && q.reply.is_some_and(text)
                        }
                        Some(HostOp::Rows(op)) => op.valid(q, mask, kind),
                        Some(HostOp::Hdf5(op, tag)) => op.valid(q, tag, pc, steps, mask, kind),
                        Some(HostOp::ReadStream(op)) => op.valid(q, mask, kind),
                        Some(HostOp::System(op, tags)) => op.valid(q, tags, pc, steps, mask, kind),
                        Some(HostOp::SystemRaise(_)) => {
                            q.reply.is_none()
                                && q.payload.is_some_and(|i| {
                                    kind(i) == Kind::Scalar
                                        && mask(i) == Some(Union::atom(crate::interval::Base::Str))
                                })
                        }
                        Some(HostOp::Arguments(_)) => {
                            q.payload.is_none()
                                && q.reply.is_some_and(|i| {
                                    kind(i) == Kind::List
                                        && mask(i) == Some(Union::atom(crate::interval::Base::Str))
                                })
                        }
                        Some(HostOp::Clock) => {
                            q.payload.is_none()
                                && q.reply.is_some_and(|i| {
                                    kind(i) == Kind::Scalar
                                        && mask(i) == Some(Union::atom(crate::interval::Base::Int))
                                })
                        }
                    }
            }
            Self::Pass(id) | Self::Yield(id) => scope(*id).is_some(),
            Self::BeginReply { end, passage } => {
                let Some(Step::Handler(op)) = steps.get(*end) else {
                    return false;
                };
                matches!(op.as_ref(), Self::Resume { owner, wrap: true, source: None, .. }
                if pc < *end
                    && scope(*owner).is_some_and(|h| *end < h.after && h.snapshot)
                    && passage.as_ref().is_none_or(|p| {
                        p.hidden.iter().all(|(_, id)| id == owner)
                            && p.outside.iter().all(|f| *owner <= f.handler && f.handler < *end)
                    }))
            }
            Self::Resume {
                owner,
                source,
                answer,
                dest,
                wrap,
                after,
                args,
                between,
                ..
            } => {
                let handler = match source {
                    None => scope(*owner),
                    Some(i)
                        if *wrap
                            && mask(*i).is_some()
                            && matches!(kind(*i),Kind::Queued(id,_) if id==*owner) =>
                    {
                        scope(*owner)
                    }
                    Some(i)
                        if !wrap
                            && kind(*i) == Kind::Answer(*owner)
                            && mask(*i).is_some()
                            && *owner < pc =>
                    {
                        table(steps, *owner)
                    }
                    _ => None,
                };
                handler.is_some_and(|h| {
                    port(*answer)
                        && between
                            .iter()
                            .all(|frame| *owner < frame.handler && frame.handler < pc)
                        && after.is_none_or(|block| {
                            *wrap
                                && source.is_none()
                                && h.valid_context(*owner, steps, pc, block.end, kind)
                        })
                        && transfer(if *wrap { h.out } else { h.value }, *dest)
                        && if *wrap {
                            args.len() == h.initial.len()
                                && args.iter().enumerate().all(|(n, &src)| {
                                    src >= h.body_end + args.len()
                                        && src < h.limit
                                        && transfer(Some(src), Some(h.body_end + n))
                                })
                        } else {
                            args.is_empty()
                        }
                })
            }
            Self::Finish { owner, result } => {
                scope(*owner).is_some_and(|h| transfer(*result, h.out))
            }
        }
    }
}

pub(super) struct Runtime<'a> {
    frames: Stack<Frame>,
    events: Vec<closure::server::Suspended>,
    provider: &'a mut Provider<'a>,
}

#[derive(Clone, Default)]
pub(super) struct Alternative(Saved<Frame>);

#[derive(Clone)]
struct Frame {
    owner: usize,
    mode: Mode,
    back: Option<Return>,
}

#[derive(Clone)]
enum Mode {
    Active(Option<Snapshot>),
    Value,
    Pending(context::Pending),
    Repeat {
        pc: usize,
        count: usize,
    },
    Reply(Rc<reply::Reply>),
    // Guard retries need the arguments of this delimiter. The raw
    // continuation stored by a queue must not retain the old queue.
    Answer(Rc<Capture>, Option<Snapshot>),
    Shallow {
        detached: bool,
        hidden: Arc<[(usize, usize)]>,
    },
    // The caller of a wrapped resume, below its installation. The index
    // names the call. Finish takes both frames at once.
    Boundary(usize, Option<reply::Entrance>),
}

#[derive(Clone)]
struct Return {
    charged: bool,
    pc: usize,
    dest: Option<usize>,
    // Only recursive installations can reenter the same arm's code.
    arm: Option<Snapshot>,
    // A suspended body may call a saved instance of its own code.
    caller: Option<(usize, Body)>,
}

pub(super) struct Capture {
    owner: usize,
    request: Request,
    next: usize,
    locals: Option<Locals>,
    choices: Choices,
}

#[derive(Clone)]
struct Request {
    send: usize,
    #[cfg(test)]
    sources: Option<Rc<[Rc<Closure>]>>,
    #[cfg(test)]
    origin: Option<Rc<observations::Origin>>,
    boundaries: usize,
    restores_arm: bool,
    above: Saved<Frame>,
    hidden: dispatch::Mask,
    protected: Arc<[usize]>,
    // A cleared value means the installing call was already crossed.
    installations: Vec<(usize, Option<Rc<Closure>>)>,
    // The replies this request has left, innermost first.
    entrances: Vec<Weak<Capture>>,
    detached: Vec<Body>,
    payload: Option<Slot>,
}

// Late callback alternatives are part of the action, even though their
// code and registers follow the handler arms in the image.
#[derive(Clone)]
struct Body {
    main: Snapshot,
    extra: Option<Snapshot>,
}

impl Body {
    fn take(h: &Code, cells: &[Slot]) -> Option<Self> {
        let extra = if h.limit < h.extent {
            Some(Snapshot::take(cells, h.limit..h.extent)?)
        } else {
            None
        };
        Some(Self {
            main: Snapshot::take(cells, h.first..h.body_end)?,
            extra,
        })
    }
    fn restore(&self, cells: &mut [Slot], choices: &mut Choices) {
        self.main.restore(cells, choices);
        if let Some(extra) = &self.extra {
            extra.restore(cells, choices)
        }
    }
}

#[derive(Clone)]
struct Snapshot {
    first: usize,
    data: Rc<[Slot]>,
}

impl Snapshot {
    fn take(cells: &[Slot], range: Range<usize>) -> Option<Self> {
        Some(Self::copy(range.start, cells.get(range)?))
    }

    fn copy(first: usize, data: &[Slot]) -> Self {
        Self {
            first,
            data: Rc::from(data),
        }
    }

    // A return consumes its frame, but another shot may still share
    // the saved slice. Only the last owner can exchange it with the callee.
    fn restore_owned(mut self, cells: &mut [Slot], choices: &mut Choices) {
        if let Some(data) = Rc::get_mut(&mut self.data) {
            let span = self.first..self.first + data.len();
            choices.before_writes(cells, span.clone());
            cells[span].swap_with_slice(data);
        } else {
            self.restore(cells, choices);
        }
    }

    fn restore(&self, cells: &mut [Slot], choices: &mut Choices) {
        let span = self.first..self.first + self.data.len();
        choices.before_writes(cells, span.clone());
        cells[span].clone_from_slice(&self.data);
    }
}

fn read(slot: Option<usize>, cells: &[Slot]) -> Option<Slot> {
    slot.map(|i| cells[i].clone())
}

fn put(
    dst: Option<usize>,
    value: Option<Slot>,
    cells: &mut [Slot],
    choices: &mut Choices,
) -> Option<()> {
    match (dst, value) {
        (None, None) => Some(()),
        (Some(i), Some(v)) => {
            *choices.destination(cells, i)? = v;
            Some(())
        }
        _ => None,
    }
}

impl Request {
    fn operation<'a>(&self, steps: &'a [Step]) -> Option<&'a Send> {
        let Step::Handler(op) = steps.get(self.send)? else {
            return None;
        };
        let Op::Perform(q) = op.as_ref() else {
            return None;
        };
        Some(q)
    }
}

impl<'a> Runtime<'a> {
    pub(super) fn new(provider: &'a mut Provider<'a>) -> Self {
        Self {
            frames: Stack::default(),
            events: Vec::new(),
            provider,
        }
    }

    // Fresh.Condition.Delimiters.resume. Each delimiter occupies one
    // window. A return from the first alternative can unwind the whole
    // test, so share its inner windows with the untried alternative.
    // The caller below the condition can change on a detached resume.
    pub fn alternative(&mut self, test: Range<usize>) -> Option<Alternative> {
        let mut saved = Alternative::default();
        while self.frames.top().is_some_and(|f| test.contains(&f.owner)) {
            saved.0 = saved.0.cons(self.frames.cut()?);
        }
        self.resume_alternative(&saved);
        Some(saved)
    }

    pub fn resume_alternative(&mut self, saved: &Alternative) {
        if saved.0.iter().next().is_some() {
            self.frames.restore(&saved.0);
        }
    }

    pub fn empty(&self) -> bool {
        self.frames.is_empty()
    }

    #[inline]
    fn bypasses_top(&self, to: usize, steps: &[Step]) -> Option<bool> {
        let Some(frame) = self.frames.top() else {
            return Some(false);
        };
        let id = frame.owner;
        Some(to <= id || to >= table(steps, id)?.after)
    }

    // Nonlocal lexical exits discard bypassed delimiters. Keep the
    // stack space for dropping whole frames off the usual branch path.
    #[inline]
    pub fn jump(&mut self, to: usize, steps: &[Step]) -> Option<()> {
        if self.bypasses_top(to, steps)? {
            self.unwind(to, steps)?;
        }
        Some(())
    }

    #[inline(never)]
    fn unwind(&mut self, to: usize, steps: &[Step]) -> Option<()> {
        loop {
            self.frames.pop()?;
            if !self.bypasses_top(to, steps)? {
                return Some(());
            }
        }
    }

    fn answer(&self, owner: usize) -> Option<Rc<Capture>> {
        self.frames.frames().find_map(|frame| match &frame.mode {
            Mode::Answer(k, _) if frame.owner == owner => Some(k.clone()),
            Mode::Reply(p) if frame.owner == owner => Some(p.resume.clone()),
            _ => None,
        })
    }

    pub fn execute(
        &mut self,
        op: &Op,
        pc: usize,
        steps: &[Step],
        cells: &mut [Slot],
        choices: &mut Choices,
        publish: &mut impl FnMut(Option<usize>, &super::Value) -> Option<()>,
    ) -> Option<usize> {
        match op {
            Op::Closing(c) => c.execute(self, pc, steps, cells, choices),
            Op::List(op) => {
                op.execute(self, steps, cells, choices)?;
                Some(pc)
            }
            Op::Enter(h) => {
                #[cfg(test)]
                let tracing = observations::REPORT.with_borrow(Option::is_some);
                #[cfg(not(test))]
                let tracing = false;
                if !tracing
                    && let Some(plan) = &h.collect
                    && let Some(xs) = plan.run(cells)
                {
                    *choices.destination(cells, h.out?)? = Slot::List(xs);
                    return Some(h.after);
                }
                h.install(h.initial.iter().copied(), cells, choices)?;
                self.frames.delimiter(Frame {
                    owner: pc - 1,
                    mode: Mode::Active(h.parameters(cells)?),
                    back: None,
                });
                Some(pc)
            }
            Op::Procedure(h) => Some(h.after),
            Op::BeginReply { end, passage } => {
                self.begin_reply(*end, passage.as_ref(), pc, steps, cells, choices)
            }
            Op::Invoke(call) => call.execute(self, pc, steps, cells, choices),
            Op::Perform(q) if !choices.has_pending() && self.uncaught_write(q, steps) => {
                // Host writes have no reply slot. The payload is already
                // evaluated. Keep the normal publisher and failure order.
                publish(None, &cells.get(q.payload?)?.atom()?.value)?;
                Some(pc)
            }
            Op::Perform(q) => self.dispatch(
                Request {
                    send: pc - 1,
                    #[cfg(test)]
                    sources: observations::Search::capture(q, cells),
                    #[cfg(test)]
                    origin: None,
                    boundaries: 0,
                    restores_arm: false,
                    above: Saved::default(),
                    // Static owner IDs mark the current activation. On a
                    // recursive crossing that same ID can denote a visible
                    // caller handler. Update the mask of this request only.
                    hidden: dispatch::Mask::Shared(q.hidden.clone()),
                    protected: q.protected.clone(),
                    installations: q
                        .installations
                        .iter()
                        .map(|&(owner, slot, parent)| {
                            let Slot::Closure(value) = cells.get(slot)? else {
                                return None;
                            };
                            Some((owner, Some(value.installation(parent))))
                        })
                        .collect::<Option<_>>()?,
                    entrances: Vec::new(),
                    detached: Vec::new(),
                    payload: read(q.payload, cells),
                },
                0,
                steps,
                cells,
                choices,
                publish,
            ),
            Op::Pass(id) => {
                let frame = self.frames.pop()?;
                if frame.owner != *id {
                    return None;
                }
                let Mode::Answer(k, activation) = frame.mode else {
                    return None;
                };
                choices.restore(&k.choices);
                self.frames.delimiter(Frame {
                    mode: Mode::Active(activation),
                    ..frame
                });
                self.dispatch(k.request.clone(), k.next, steps, cells, choices, publish)
            }
            Op::Resume {
                owner,
                source,
                hidden,
                between,
                answer,
                dest,
                wrap,
                after,
                args,
            } => {
                if *wrap && self.is_reply(*owner, pc) {
                    return self.finish_reply(*owner, *answer, steps, cells, choices);
                }
                let saved = match source {
                    Some(i) => {
                        let Slot::Answer(k) = cells.get(*i)? else {
                            return None;
                        };
                        if k.owner != *owner {
                            return None;
                        }
                        k.clone()
                    }
                    None => self.answer(*owner)?,
                };
                let q = saved.request.operation(steps)?;
                let reply = read(*answer, cells);
                let h = table(steps, *owner)?;
                let next = after.map_or(pc, |block| block.end);
                let window = if after.is_some_and(|block| !block.raw_only) {
                    Some(Snapshot::take(cells, h.body_end..h.limit)?)
                } else {
                    None
                };
                let tail = *wrap
                    && Op::finishes(steps, next, *owner, *dest)
                    && self.frames.top().is_some_and(|f| f.owner == *owner);
                let back = if tail {
                    self.frames.pop()?.back
                } else {
                    let arm = if let Some(snapshot) = &window {
                        Some(snapshot.clone())
                    } else if *wrap
                        || saved.request.restores_arm
                        || saved.request.touches(h.body_end..h.limit)
                    {
                        Some(Snapshot::take(cells, h.body_end..h.limit)?)
                    } else {
                        None
                    };
                    let caller = if !wrap
                        && source.is_some()
                        && let Some(id) = saved.conflict(pc, steps)
                    {
                        Some((id, Body::take(table(steps, id)?, cells)?))
                    } else {
                        None
                    };
                    Some(Return {
                        charged: false,
                        caller,
                        pc: next,
                        dest: *dest,
                        arm,
                    })
                };
                let back = if *wrap && !tail && !(between.is_empty() && hidden.is_empty()) {
                    self.boundary(*owner, pc - 1, None, back)
                } else {
                    back
                };
                let mode = if *wrap {
                    h.install(args.iter().copied().map(Some), cells, choices)?;
                    Mode::Active(h.parameters(cells)?)
                } else {
                    Mode::Shallow {
                        detached: source.is_some(),
                        hidden: hidden.clone(),
                    }
                };
                self.frames.delimiter(Frame {
                    owner: *owner,
                    mode,
                    back,
                });
                #[cfg(test)]
                let shot = saved.request.observe_resume(
                    &self.frames,
                    *owner,
                    *wrap,
                    after.is_some(),
                    !h.initial.is_empty(),
                );
                if after.is_some() {
                    self.restore_context(*owner, pc, window, &saved.request.above)?;
                } else {
                    self.restore_reply(*owner, h, &saved.request.above, cells)?;
                }
                #[cfg(test)]
                if let Some(shot) = shot {
                    shot.finish(&self.frames, &saved.request.above);
                }
                if let Some(locals) = &saved.locals {
                    locals.restore(cells, choices);
                }
                // ScriptFair.overlap: the innermost copy wins.
                for other in saved.request.detached.iter().rev() {
                    other.restore(cells, choices);
                }
                if source.is_some() && !wrap {
                    choices.enter(false);
                }
                choices.restore(&saved.choices);
                let next = saved.request.send + 1;
                // Release the last shot before writing into its action.
                // A queued or otherwise shared shot still owns its locals.
                drop(saved);
                put(q.reply, reply, cells, choices)?;
                Some(next)
            }
            Op::Yield(id) => {
                let mut frame = self.frames.pop()?;
                if frame.owner != *id {
                    return None;
                }
                if let Mode::Pending(pending) = frame.mode {
                    frame = pending.expand(*id, table(steps, *id)?, &mut self.frames)?;
                }
                match frame.mode {
                    Mode::Repeat { pc, count } => {
                        if count > 1 {
                            self.frames.push(Frame {
                                mode: Mode::Repeat {
                                    pc,
                                    count: count - 1,
                                },
                                ..frame
                            });
                        }
                        Some(pc)
                    }
                    Mode::Active(state) => {
                        if let Some(args) = state {
                            args.restore(cells, choices);
                        }
                        self.frames.delimiter(Frame {
                            mode: Mode::Value,
                            ..frame
                        });
                        Some(pc)
                    }
                    Mode::Shallow { detached, .. } => {
                        if detached {
                            choices.leave()?;
                        }
                        deliver(
                            frame,
                            table(steps, *id)?,
                            table(steps, *id)?.value,
                            cells,
                            choices,
                        )
                    }
                    _ => None,
                }
            }
            Op::Finish { owner, result } => {
                let mut frame = self.frames.pop()?;
                if frame.owner != *owner || !matches!(frame.mode, Mode::Answer(..) | Mode::Value) {
                    return None;
                }
                if frame.back.is_none()
                    && self
                        .frames
                        .top()
                        .is_some_and(|f| matches!(f.mode, Mode::Boundary(..)))
                {
                    frame.back = self.frames.pop()?.back;
                }
                deliver(frame, table(steps, *owner)?, *result, cells, choices)
            }
        }
    }

    // A reinstalled handler sees a request first. If it declines, the
    // request then crosses the call to k, as it does for a bare shot.
    // Keep that crossing in a window of its own, together with the caller.
    fn boundary(
        &mut self,
        owner: usize,
        site: usize,
        entrance: Option<reply::Entrance>,
        back: Option<Return>,
    ) -> Option<Return> {
        self.frames.delimiter(Frame {
            owner,
            mode: Mode::Boundary(site, entrance),
            back,
        });
        None
    }

    // Each handler owns a separate immutable stack window. Failed
    // payload tests restart the search at the next arm with the same
    // request. A skipped window is reinstated in full on resumption.
    fn dispatch(
        &mut self,
        mut request: Request,
        mut start: usize,
        steps: &[Step],
        cells: &mut [Slot],
        choices: &mut Choices,
        publish: &mut impl FnMut(Option<usize>, &super::Value) -> Option<()>,
    ) -> Option<usize> {
        let q = request.operation(steps)?;
        #[cfg(test)]
        let mut trace = observations::Search::begin(&self.frames, q, &request, steps, start);
        loop {
            let Some(window) = self.frames.cut() else {
                #[cfg(test)]
                if let Some(log) = trace {
                    request.origin = Some(log.finish(None, &request.above, &self.frames));
                }
                // The terminal interpreter sees only requests forwarded by
                // every user clause. A host reply resumes the original send
                // with all skipped frames and their registers restored.
                let host = q.host?;
                #[cfg(test)]
                let shot = request.observe_host(&self.frames);
                self.frames.restore(&request.above);
                #[cfg(test)]
                if let Some(shot) = shot {
                    shot.finish(&self.frames, &request.above);
                }
                for other in request.detached.iter().rev() {
                    other.restore(cells, choices);
                }
                match host {
                    HostOp::Write => publish(None, &request.payload.as_ref()?.atom()?.value)?,
                    HostOp::Raise(label) => {
                        (self.provider)(request.send, RequestKind::Raise(label));
                        return None;
                    }
                    HostOp::Listen(_)
                    | HostOp::Port
                    | HostOp::Accept(_)
                    | HostOp::Respond(_)
                    | HostOp::NetRaise(_) => {
                        return self.server(&request, steps, cells, choices, publish);
                    }
                    HostOp::Metadata(tags) => {
                        let Slot::List(bytes) = request.payload.as_ref()? else {
                            return None;
                        };
                        let answer = tags.reply((self.provider)(
                            request.send,
                            RequestKind::Metadata(bytes.slice()),
                        )?)?;
                        put(q.reply, Some(answer), cells, choices)?;
                    }
                    HostOp::File(op, tags) => {
                        let answer = op.reply(tags, request.payload.as_ref()?, |request_kind| {
                            (self.provider)(request.send, request_kind)
                        })?;
                        put(q.reply, answer, cells, choices)?;
                    }
                    op @ (HostOp::Window | HostOp::Resource | HostOp::Shape(_)) => {
                        let super::Value::Text(input) = &request.payload.as_ref()?.atom()?.value
                        else {
                            return None;
                        };
                        let task = match op {
                            HostOp::Window => RequestKind::Window(input),
                            HostOp::Resource => RequestKind::Resource(input),
                            HostOp::Shape(action) => RequestKind::Shape(action, input),
                            _ => return None,
                        };
                        let text = match (op, (self.provider)(request.send, task)?) {
                            (HostOp::Window, Response::Window(text))
                            | (HostOp::Resource, Response::Resource(text))
                            | (HostOp::Shape(_), Response::Shape(text)) => text,
                            _ => return None,
                        };
                        put(
                            q.reply,
                            Some(Slot::scalar(super::Value::Text(text))),
                            cells,
                            choices,
                        )?;
                    }
                    HostOp::Rows(op) => {
                        let answer = op.reply(request.payload.as_ref(), |kind| {
                            (self.provider)(request.send, kind)
                        })?;
                        put(q.reply, answer, cells, choices)?;
                    }
                    HostOp::Hdf5(op, tag) => {
                        let answer = op.reply(tag, request.payload.as_ref()?, |kind| {
                            (self.provider)(request.send, kind)
                        })?;
                        put(q.reply, answer, cells, choices)?;
                    }
                    HostOp::System(op, tags) => {
                        let answer = op.reply(tags, request.payload.as_ref(), |kind| {
                            (self.provider)(request.send, kind)
                        })?;
                        put(q.reply, Some(answer), cells, choices)?;
                    }
                    HostOp::SystemRaise(op) => {
                        let super::Value::Text(message) = &request.payload.as_ref()?.atom()?.value
                        else {
                            return None;
                        };
                        (self.provider)(request.send, RequestKind::SystemRaise(op, message));
                        return None;
                    }
                    HostOp::ReadStream(op) => {
                        let answer = op.reply(request.payload.as_ref()?, |kind| {
                            (self.provider)(request.send, kind)
                        })?;
                        put(q.reply, answer, cells, choices)?;
                    }
                    HostOp::Arguments(source) => {
                        let Response::Arguments(args) =
                            (self.provider)(request.send, RequestKind::Arguments(source))?
                        else {
                            return None;
                        };
                        put(q.reply, Some(Slot::List(args.0)), cells, choices)?;
                    }
                    HostOp::Clock => {
                        let Response::Clock(nanos) =
                            (self.provider)(request.send, RequestKind::Clock)?
                        else {
                            return None;
                        };
                        put(
                            q.reply,
                            Some(Slot::scalar(super::Value::Num(nanos))),
                            cells,
                            choices,
                        )?;
                    }
                }
                return Some(request.send + 1);
            };
            let frame = window.first();
            let id = frame.owner;
            let h = table(steps, id)?;
            let matched = request.probe(q, frame, h, steps, start, &mut dispatch::Ordinary);
            #[cfg(test)]
            if let Some(log) = &mut trace {
                log.visit(&window, &request);
            }
            if let Some((i, clause)) = matched {
                #[cfg(test)]
                if let Some(log) = trace {
                    request.origin =
                        Some(log.finish(Some((id, i, clause.entry)), &request.above, &self.frames));
                }
                let locals = if h.snapshot && (h.first < h.body_end || h.limit < h.extent) {
                    Some(Locals::capture(h, cells, choices)?)
                } else {
                    None
                };
                let Mode::Active(activation) = &frame.mode else {
                    return None;
                };
                if let Some(args) = activation {
                    args.restore(cells, choices);
                }
                let pending = choices.cut(id, request.boundaries)?;
                put(clause.payload, request.payload.clone(), cells, choices)?;
                let capture = Capture {
                    owner: id,
                    request,
                    next: i + 1,
                    locals,
                    choices: pending,
                };
                self.frames.delimiter(Frame {
                    owner: id,
                    mode: Mode::Answer(Rc::new(capture), activation.clone()),
                    back: frame.back.clone(),
                });
                return Some(clause.entry);
            }
            request.skip(frame, h, steps, cells, choices)?;
            start = 0;
            request.above = request.above.cons(window);
        }
    }
}

fn deliver(
    frame: Frame,
    code: &Code,
    result: Option<usize>,
    cells: &mut [Slot],
    choices: &mut Choices,
) -> Option<usize> {
    let value = read(result, cells);
    if let Some(back) = frame.back {
        if back.charged {
            choices.leave()?;
        }
        if let Some((_, parent)) = back.caller {
            parent.main.restore_owned(cells, choices);
            if let Some(extra) = parent.extra {
                extra.restore_owned(cells, choices);
            }
        }
        if let Some(arm) = back.arm {
            arm.restore_owned(cells, choices);
        }
        put(back.dest, value, cells, choices)?;
        Some(back.pc)
    } else {
        put(code.out, value, cells, choices)?;
        Some(code.after)
    }
}

#[test]
fn guarded_tail_arms_cannot_skip_a_transfer_or_hide_an_action_write() {
    let mut code = Code {
        collect: None,
        snapshot: false,
        first: 2,
        body_end: 5,
        initial: Box::new([]),
        limit: 7,
        extent: 7,
        value: None,
        out: None,
        after: 7,
        clauses: vec![Clause {
            operation: 0,
            payload: Some(5),
            entry: 1,
        }],
    };
    let guard = |target| Step::Unless { test: 5, target };
    let finish = || {
        Step::Handler(Box::new(Op::Finish {
            owner: 0,
            result: None,
        }))
    };
    let mut steps = [
        Step::Jump(1),
        guard(5),
        guard(4),
        Step::Eval(6),
        Step::Jump(5),
        finish(),
        finish(),
    ];
    assert!(code.tail_only(0, &steps));
    code.extent += 1;
    assert!(!code.tail_only(0, &steps));
    code.extent -= 1;
    for target in [0, 1, 6, 7, usize::MAX] {
        steps[1] = guard(target);
        assert!(!code.tail_only(0, &steps));
    }
    steps[1] = guard(5);
    for step in [
        Step::Eval(4),
        Step::Set { from: 6, to: 2 },
        Step::Jump(1),
        Step::Jump(6),
        finish(),
    ] {
        steps[3] = step;
        assert!(!code.tail_only(0, &steps));
    }
}

#[test]
fn jumps_pop_exactly_the_bypassed_handlers_even_after_restoring_an_alternative() {
    let code = |after| Code {
        collect: None,
        snapshot: true,
        first: 0,
        body_end: 0,
        initial: Box::new([]),
        limit: 0,
        extent: 0,
        value: None,
        out: None,
        after,
        clauses: vec![],
    };
    let mut steps: Vec<_> = (0..10).map(Step::Eval).collect();
    steps[1] = Step::Handler(Box::new(Op::Enter(code(8))));
    steps[3] = Step::Handler(Box::new(Op::Procedure(code(6))));
    for restored in [false, true] {
        for to in 0..steps.len() {
            let mut provider = |_, _: RequestKind<'_>| None;
            let mut runtime = Runtime::new(&mut provider);
            for owner in [1, 3] {
                runtime.frames.delimiter(Frame {
                    owner,
                    mode: Mode::Active(None),
                    back: None,
                });
            }
            if restored {
                runtime.alternative(1..4).unwrap();
            }
            runtime.jump(to, &steps).unwrap();
            let owners: Vec<_> = runtime.frames.frames().map(|f| f.owner).collect();
            let expected: &[usize] = match to {
                4 | 5 => &[3, 1],
                2 | 3 | 6 | 7 => &[1],
                _ => &[],
            };
            assert_eq!(owners, expected, "restored={restored}, to={to}");
        }
    }
}

#[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
mod print_host {
    use super::{ArgSource, HostOp, ShapeOp};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    #[derive(Serialize, Deserialize)]
    enum Tag {
        Write,
        Arguments(ArgSource),
        Shape(ShapeOp),
        Resource,
        Window,
        Clock,
    }

    pub(super) fn serialize<S: Serializer>(
        value: &Option<HostOp>,
        s: S,
    ) -> Result<S::Ok, S::Error> {
        let tag = match *value {
            Some(HostOp::Write) => Some(Tag::Write),
            Some(HostOp::Shape(op)) => Some(Tag::Shape(op)),
            Some(HostOp::Arguments(src)) => Some(Tag::Arguments(src)),
            Some(HostOp::Resource) => Some(Tag::Resource),
            Some(HostOp::Window) => Some(Tag::Window),
            Some(HostOp::Clock) => Some(Tag::Clock),
            Some(_) => return Err(serde::ser::Error::custom("unsupported host operation")),
            None => None,
        };
        tag.serialize(s)
    }
    pub(super) fn deserialize<'d, D: Deserializer<'d>>(d: D) -> Result<Option<HostOp>, D::Error> {
        Ok(Option::<Tag>::deserialize(d)?.map(|tag| match tag {
            Tag::Write => HostOp::Write,
            Tag::Shape(op) => HostOp::Shape(op),
            Tag::Arguments(src) => HostOp::Arguments(src),
            Tag::Resource => HostOp::Resource,
            Tag::Window => HostOp::Window,
            Tag::Clock => HostOp::Clock,
        }))
    }
}
