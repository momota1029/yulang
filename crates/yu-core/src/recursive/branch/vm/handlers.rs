//! §5.2–5.5. Delimiters are control frames in the ordinary script VM.
//! Each cut retains the unmatched inner windows, but never the matching
//! active delimiter. A new return address replaces it on each resume.
use super::{Slot, Step, choices::Choices};
use crate::{
    effect::stack::{Saved, Stack},
    recursive::branch::Union,
};
use std::{ops::Range, rc::Rc, sync::Arc};

mod call;
mod context;
pub(crate) use context::After;
#[cfg(test)]
pub(crate) mod observations;
mod reply;
pub(crate) mod visibility;
pub(crate) use call::Call;
mod queue;
pub(crate) use queue::ListStep;
pub(super) use queue::Queue;
mod closure;
pub(super) use closure::Closure;
pub(crate) use closure::{Closing, Kind, Source};

#[derive(Clone)]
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
    },
    Resume {
        owner: usize,
        source: Option<usize>,
        // New delimiters around this bare shot, including procedure probes.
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
pub(crate) struct Code {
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
pub(crate) struct Clause {
    pub operation: usize,
    pub payload: Option<usize>,
    pub entry: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum HostOp {
    Write,
    Arguments,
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

pub(crate) enum RequestKind<'a> {
    Arguments,
    Clock,
    Listen(&'a num_bigint::BigInt),
    Port(&'a num_bigint::BigInt),
    Accept(&'a num_bigint::BigInt),
    Respond {
        slot: &'a num_bigint::BigInt,
        payload: &'a [super::Value],
    },
    NetRaise(&'static str),
    Metadata(&'a [super::Value]),
    File {
        op: FileOp,
        path: &'a [super::Value],
        text: Option<&'a str>,
    },
    Raise(&'static str),
}
pub(crate) enum Response {
    Arguments(Vec<Arc<str>>),
    Clock(num_bigint::BigInt),
    Listen(num_bigint::BigInt),
    Port(num_bigint::BigInt),
    // One answer per host event, in order: metadata, bytes, reply slot.
    Accept(Vec<(num_bigint::BigInt, Vec<u8>, num_bigint::BigInt)>),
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
pub(crate) struct Intervening {
    pub handler: usize,
    pub scopes: Arc<[usize]>,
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
pub(crate) struct Send {
    pub protected: Arc<[usize]>,
    pub installations: Arc<[(usize, usize)]>,
    pub operation: usize,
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

    // ScriptHandler.elide. A straight-line arm may only exit or transfer
    // to a fresh installation in tail position. Its payload, locals and
    // explicit writes must leave the suspended region unchanged.
    pub(crate) fn tail_only(&self, owner: usize, steps: &[Step]) -> bool {
        let outside = |i| !(self.first..self.body_end).contains(&i);
        if !self.clauses.iter().all(|a| a.payload.is_none_or(outside)) {
            return false;
        }
        let Some(start) = self.clauses.iter().map(|a| a.entry).min() else {
            return true;
        };
        for (i, step) in steps.iter().enumerate().take(self.after).skip(start) {
            match step {
                Step::Eval(i) if outside(*i) => (),
                Step::EvalRange { start, end } if *end <= self.first || *start >= self.body_end => {
                    ()
                }
                Step::Set { to, .. } if outside(*to) => (),
                Step::Match { result, .. } if *result >= self.body_end => (),
                Step::Handler(control) => match control.as_ref() {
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
                let installed = q.installations.iter().all(|&(owner, slot)| {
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
                        Some(HostOp::Arguments) => {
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
            Self::BeginReply { end } => {
                let Some(Step::Handler(op)) = steps.get(*end) else {
                    return false;
                };
                matches!(op.as_ref(), Self::Resume { owner, wrap: true, source: None, .. }
                    if pc < *end && scope(*owner).is_some_and(|h| *end < h.after && h.snapshot))
            }
            Self::Resume {
                owner,
                source,
                answer,
                dest,
                wrap,
                after,
                args,
                hidden,
                between,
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
                            .all(|frame| !wrap && *owner < frame.handler && frame.handler < pc)
                        && after.is_none_or(|block| {
                            *wrap
                                && source.is_none()
                                && hidden.is_empty()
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
    Active,
    Value,
    Pending(context::Pending),
    Repeat {
        pc: usize,
        count: usize,
    },
    Reply(Rc<reply::Reply>),
    Answer(Rc<Capture>),
    Shallow {
        detached: bool,
        hidden: Arc<[(usize, usize)]>,
    },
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

#[derive(Clone)]
pub(super) struct Capture {
    owner: usize,
    request: Request,
    next: usize,
    locals: Option<Body>,
    choices: Choices,
}

#[derive(Clone)]
struct Request {
    send: usize,
    calls: usize,
    restores_arm: bool,
    above: Saved<Frame>,
    hidden: Vec<usize>,
    protected: Arc<[usize]>,
    // A cleared value means the installing call was already crossed.
    installations: Vec<(usize, Option<Rc<Closure>>)>,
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
        Some(Self {
            first: range.start,
            data: Rc::from(cells.get(range)?),
        })
    }

    fn restore(&self, cells: &mut [Slot], choices: &mut Choices) {
        for (i, x) in self.data.iter().enumerate() {
            let target = self.first + i;
            choices.save(target, &cells[target]);
            cells[target] = x.clone();
        }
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
            let cell = cells.get_mut(i)?;
            choices.save(i, cell);
            *cell = v;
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
        while self
            .frames
            .frames()
            .next()
            .is_some_and(|f| test.contains(&f.owner))
        {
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

    // Nonlocal lexical exits also discard bypassed delimiters.
    pub fn jump(&mut self, to: usize, steps: &[Step]) -> Option<()> {
        if self.empty() {
            return Some(());
        }
        loop {
            let Some(id) = self.frames.frames().next().map(|f| f.owner) else {
                return Some(());
            };
            if id < to && to < table(steps, id)?.after {
                return Some(());
            }
            self.frames.pop()?;
        }
    }

    fn answer(&self, owner: usize) -> Option<Rc<Capture>> {
        self.frames.frames().find_map(|frame| match &frame.mode {
            Mode::Answer(k) if frame.owner == owner => Some(k.clone()),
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
                h.install(h.initial.iter().copied(), cells, choices)?;
                self.frames.delimiter(Frame {
                    owner: pc - 1,
                    mode: Mode::Active,
                    back: None,
                });
                Some(pc)
            }
            Op::Procedure(h) => Some(h.after),
            Op::BeginReply { end } => self.begin_reply(*end, pc, steps, cells, choices),
            Op::Invoke(call) => call.execute(self, pc, steps, cells, choices),
            Op::Perform(q) => self.dispatch(
                Request {
                    send: pc - 1,
                    calls: 0,
                    restores_arm: false,
                    above: Saved::default(),
                    hidden: Vec::new(),
                    protected: q.protected.clone(),
                    installations: q
                        .installations
                        .iter()
                        .map(|&(owner, slot)| {
                            let Slot::Closure(value) = cells.get(slot)? else {
                                return None;
                            };
                            Some((owner, Some(value.clone())))
                        })
                        .collect::<Option<_>>()?,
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
                let Mode::Answer(k) = frame.mode else {
                    return None;
                };
                choices.restore(&k.choices);
                self.frames.delimiter(Frame {
                    mode: Mode::Active,
                    ..frame
                });
                self.dispatch(k.request.clone(), k.next, steps, cells, choices, publish)
            }
            Op::Resume {
                owner,
                source,
                hidden,
                between: _,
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
                    && self
                        .frames
                        .frames()
                        .next()
                        .is_some_and(|f| f.owner == *owner);
                let back = if tail {
                    self.frames.pop()?.back
                } else {
                    let arm = if let Some(snapshot) = &window {
                        Some(snapshot.clone())
                    } else if *wrap || saved.request.restores_arm {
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
                let mode = if *wrap {
                    h.install(args.iter().copied().map(Some), cells, choices)?;
                    Mode::Active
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
                if after.is_some() {
                    self.restore_context(*owner, pc, window, &saved.request.above)?;
                } else {
                    self.restore_reply(*owner, h, &saved.request.above, cells)?;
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
                put(q.reply, reply, cells, choices)?;
                Some(saved.request.send + 1)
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
                    Mode::Active => {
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
                let frame = self.frames.pop()?;
                if frame.owner != *owner || !matches!(frame.mode, Mode::Answer(_) | Mode::Value) {
                    return None;
                }
                deliver(frame, table(steps, *owner)?, *result, cells, choices)
            }
        }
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
        loop {
            let Some(window) = self.frames.cut() else {
                // The terminal interpreter sees only requests forwarded by
                // every user clause. A host reply resumes the original send
                // with all skipped frames and their registers restored.
                let host = q.host?;
                self.frames.restore(&request.above);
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
                    HostOp::Arguments => {
                        let Response::Arguments(args) =
                            (self.provider)(request.send, RequestKind::Arguments)?
                        else {
                            return None;
                        };
                        let values = args.into_iter().map(super::Value::Text).collect();
                        put(
                            q.reply,
                            Some(Slot::List(super::lists::List::leaf(values))),
                            cells,
                            choices,
                        )?;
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
            if let Mode::Reply(p) = &frame.mode {
                p.suspend(h, &mut request, cells, choices)?;
            }
            if matches!(frame.mode, Mode::Pending(_)) {
                request.restores_arm = true;
            }
            if let Mode::Shallow { detached, hidden } = &frame.mode {
                // A bare shot may itself be cut before its return.
                request.restores_arm |= frame.back.as_ref().is_some_and(|back| back.arm.is_some());
                // The resumed body can lie outside the new delimiter's
                // register interval. Include it in subsequent captures.
                if *detached {
                    if let Some((outer, parent)) =
                        frame.back.as_ref().and_then(|b| b.caller.as_ref())
                    {
                        request
                            .detached
                            .push(Body::take(table(steps, *outer)?, cells)?);
                        parent.restore(cells, choices);
                    } else {
                        request.detached.push(Body::take(h, cells)?);
                    }
                }
                // ScriptPermission.recursive. A protected callback
                // skips the handlers introduced by this invocation,
                // without concealing handlers in its original scope.
                let crossing = frame.back.as_ref().and_then(|back| {
                    let Step::Handler(op) = steps.get(back.pc.checked_sub(1)?)? else {
                        return None;
                    };
                    Some((back, op.as_ref()))
                });
                if (q.hidden.contains(&id) || request.hidden.contains(&id))
                    && let Some((back, op)) = crossing
                {
                    if let Op::Resume { between, .. } = op {
                        // Same operation, different origins: a local send in
                        // the same suffix must still see the new handlers.
                        for frame in between.iter() {
                            let blocked = frame.blocks(&request.protected);
                            #[cfg(test)]
                            observations::frame(frame, &request.protected, blocked);
                            if blocked && !request.hidden.contains(&frame.handler) {
                                request.hidden.push(frame.handler);
                            }
                        }
                    }
                    if let Op::Invoke(call) = op {
                        // A newly installed closure sees the caller of this
                        // activation. Forwarding the same value does not reset
                        // its boundary. Capture identity survives multi-shot.
                        let visible = back.caller.as_ref().is_some_and(|(_, saved)| {
                            request.installations.iter_mut().any(|(owner, value)| {
                                if *owner != id
                                    || value
                                        .as_ref()
                                        .is_some_and(|v| !call.installed(&saved.main, v))
                                {
                                    return false;
                                }
                                *value = None;
                                true
                            })
                        });
                        for &handler in &call.between {
                            if visible {
                                request.hidden.retain(|&old| old != handler);
                            } else if !request.hidden.contains(&handler) {
                                request.hidden.push(handler);
                            }
                        }
                    }
                }
                // A shared procedure's send acquires its caller's
                // protections on crossing the particular call site.
                if let Some((_, Op::Invoke(call))) = crossing
                    && let Some((_, guards)) =
                        call.protection.iter().find(|(op, _)| *op == q.operation)
                {
                    request.protected = if request.protected.is_empty() {
                        guards.clone()
                    } else {
                        request
                            .protected
                            .iter()
                            .chain(guards.iter().filter(|at| !request.protected.contains(at)))
                            .copied()
                            .collect()
                    };
                }
                for &(op, id) in hidden.iter() {
                    if op == q.operation && !request.hidden.contains(&id) {
                        request.hidden.push(id);
                    }
                }
            }
            if matches!(frame.mode, Mode::Active)
                && !q.hidden.contains(&id)
                && !request.hidden.contains(&id)
                && let Some((i, clause)) = h
                    .clauses
                    .iter()
                    .enumerate()
                    .skip(start)
                    .find(|(_, a)| a.operation == q.operation)
            {
                let locals = if h.snapshot && (h.first < h.body_end || h.limit < h.extent) {
                    Some(Body::take(h, cells)?)
                } else {
                    None
                };
                let pending = choices.cut(id, request.detached.len() + request.calls)?;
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
                    mode: Mode::Answer(Rc::new(capture)),
                    back: frame.back.clone(),
                });
                return Some(clause.entry);
            }
            if frame.back.as_ref().is_some_and(|b| b.charged) {
                request.calls += 1;
            }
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
            parent.restore(cells, choices);
        }
        if let Some(arm) = back.arm {
            arm.restore(cells, choices);
        }
        put(back.dest, value, cells, choices)?;
        Some(back.pc)
    } else {
        put(code.out, value, cells, choices)?;
        Some(code.after)
    }
}
