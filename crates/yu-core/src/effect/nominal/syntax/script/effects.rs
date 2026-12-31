//! Ordinary script control flow, §5.2–5.5. The argument of a handler
//! runs inside the delimiter. Its arms and unwrapped continuations do not.
use super::super::{
    children, declarations,
    expressions::strip,
    modules::{EffectNames, EffectSlot},
    one_value_name, value_name,
};
use super::*;
use crate::{
    effect::{Mark, call::Permission},
    recursive::branch::{
        Rational,
        handlers::{
            After, Clause, Code, FileOp, Hdf5Op, HostOp, Intervening, Op as Control, Passage,
            ReadStreamOp, RowOp, Send, SystemOp, SystemTags,
        },
    },
};
use registers::ScalarTag;

mod accumulator;
mod callback;
mod method_argument;
pub(super) use callback::{Callback, PacketOrigin, Parameter, Visibility};
pub(super) use method_argument::{ArgumentShape, MethodArgument};
mod computation;
pub(super) use computation::Computation;
mod catalog;
mod emit;
mod errors;
pub(super) use errors::ErrorHandler;
pub(super) use errors::Tag;
mod escape;
mod file;
pub(super) use file::path;
mod fresh;
mod graph;
mod late;
mod list_cell;
mod local;
mod methods;
mod net;
pub(super) use net::bytes;
mod system;
pub(super) use methods::Receiver;
pub(super) mod packet;
mod specialization;
use packet::{Payload, ReplyProduct};
mod ports;
mod queue;
mod recursive;
mod reentry;
pub(super) use reentry::Invocation;
mod render;
mod reply;
mod shared;
mod state;
pub(super) use state::Bound;
mod tail;
pub(super) use tail::unit_lambda;
mod testing;
mod thunk;
pub(super) use catalog::{Catalog, Template};

// The recursive ABI uses one slot per leaf occurrence. Bound
// expansion of shared products both at calls and reinstallation.
const PRODUCT_LIMIT: usize = 4096;
const PRODUCT_DEPTH: usize = 128;

// Static part of an inline catch in a fixed catalog. The current
// visibility and the delimiter identity never belong to this table.
pub(super) struct Catch {
    body: Node,
    arms: Rc<catalog::Arms>,
    parents: Rc<Vec<u64>>,
}

#[derive(Default)]
pub(super) struct Effects {
    pub(super) in_box: bool,
    pub(super) manuscript: Option<manuscript::Reader>,
    #[cfg(test)]
    pub(super) packets: Vec<attached::table::Packet>,
    pub catalog: Catalog,
    testing: HashMap<usize, Option<Data>>,
    file: file::Replies,
    products: HashMap<ReplyProduct, packet::ProductReply>,
    net: Option<Box<net::Replies>>,
    system: HashMap<SystemOp, system::Replies>,
    pub intercept_output: bool,
    pub host_sites: HashMap<usize, host::Location>,
    ports: ports::Ports,
    pub(super) next_local: usize,
    pub(super) crossings: usize,
    active: Vec<usize>,
    emitting_arms: Vec<(Rc<Template>, Node)>,
    nullary_entries: Vec<Node>,
    replies: HashMap<usize, reply::Sites>,
    parents: HashMap<usize, Rc<Vec<u64>>>,
    closures: HashMap<usize, Rc<[escape::Alternative]>>,
    item_cells: HashMap<usize, list_cell::Lifetime>,
    // Recipe tag -> declaring cell and recipe index. A join preserves
    // tags, including each packet's original field layout.
    item_owners: HashMap<usize, (usize, usize)>,
    trees: HashMap<usize, Rc<tail::Tree>>,
    renderers: Vec<render::Renderer>,
    // A data-only recipe is independent of the current captures. A
    // function payload, by contrast, keeps its own protection history.
    tree_owners: HashMap<TreeFamily, usize>,
    fresh: HashMap<usize, fresh::Family>,
    callbacks: callback::Transfers,
    installations: HashMap<usize, (usize, Rc<Permission>)>,
    // The parameter crossed by the action of a declared handler, and by
    // a reply evaluated under the reinstalled delimiter.
    boundaries: HashMap<usize, reply::Crossing>,
    origins: HashMap<usize, usize>,
    families: std::collections::HashSet<usize>,
    calling: Vec<thunk::Call>,
    tails: Vec<tail::Loop>,
    shared: Vec<shared::Entry>,
    deferred: Vec<(usize, usize)>,
    sends: Vec<Occurrence>,
    recursive: HashMap<usize, Vec<usize>>,
    // An unseeded tail reinstall forwards the final output slot as a whole.
    forwards: HashMap<usize, Vec<(usize, usize)>>,
    returns: reentry::Tables,
    stages: HashMap<usize, Rc<tail::Stage>>,
    routes: HashMap<usize, graph::Routes>,
}

#[derive(Clone)]
struct Occurrence {
    // The owner's back edge assumes this operation for arm checking.
    // Copies in resumed suffixes still depend on that same assumption.
    assumed_by: Option<usize>,
    packet: Option<PacketPort>,
    ports: ports::Ends,
    operation: usize,
    hidden: Arc<[usize]>,
    protected: Arc<[usize]>,
    pc: usize,
    before: graph::Before,
    origin: Option<graph::Origin>,
    site: Node,
}

impl Occurrence {
    // A request in the caller's document still has its own location,
    // even when the call runs a previously compiled body.
    fn locate_at_call(&mut self, caller: Option<&Node>, site: &Node) {
        if self.site.ancestors().last().as_ref() != caller {
            self.site = site.clone();
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ty {
    ProductReply(usize),
    Nominal(usize),
    NominalReply(usize),
    UnresolvedReply,
    Packet(usize),
    Record(usize, Base),
    Path(usize),
    IoResult(FileOp),
    Handle(usize, &'static str),
    Bytes(usize),
    Request(usize),
    NetResult(Option<usize>),
    SystemResult(SystemOp, Option<usize>),
    Metadata(usize),
    Local(usize),
    Param(usize),
    Unit,
    Scalar(Base),
    List(Base),
    Never,
}

// Unlike scalar/list constraints, these payloads have to preserve the
// representation of the producing value through a row projection.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum PacketPort {
    Unit,
    Product(usize),
    Variant(usize),
    Closure(usize),
}

#[derive(Clone, Copy)]
enum Port {
    Unit,
    Scalar(usize, ScalarTag),
    Sequence(usize),
    Pending(usize),
    Closure(usize),
    Variant(usize),
    Product(usize),
    Choice(usize),
    Never,
}

#[derive(Clone)]
pub(super) struct Resumption {
    source: Option<usize>,
    spec: Rc<Template>,
    owner: usize,
    operation: usize,
    reply: Ty,
    raw: Port,
    yield_pc: usize,
    wrapped: Port,
    suffix: graph::Suffix,
    state: state::Layout,
    forward_tail: Option<Rc<std::collections::HashSet<Node>>>,
}

impl Effects {
    pub(super) fn pending(&self) -> usize {
        self.sends.len()
    }

    // An unhandled request is diagnosed after the caller's handler
    // has had a chance to catch it. Keep its range in the caller's
    // source, just as for immediate diagnostics from imported bodies.
    pub(super) fn locate_sends(&mut self, first: usize, body: &Node, site: &Node) {
        if first >= self.sends.len() {
            return;
        }
        let caller = site.ancestors().last();
        if body.ancestors().last() != caller {
            for send in &mut self.sends[first..] {
                // A forced argument can already point into the caller.
                send.locate_at_call(caller.as_ref(), site);
            }
        }
    }

    pub(super) fn shadows_condition(&self, env: &Env, start: usize, parent: u64) -> bool {
        self.active
            .iter()
            .rev()
            .take_while(|&&pc| pc >= start)
            .any(|&pc| self.parents[&pc].contains(&parent) && env.visible.admits(pc, parent))
    }

    pub(super) fn unhandled(&self) -> Option<(&Node, Diagnostic)> {
        if self.sends.is_empty() {
            return None;
        }
        // A saved continuation can move its strict suffix under a
        // different handler. Check every published copy at its own PC;
        // keep the original for discarded or bypassable continuations.
        let transferred: std::collections::HashSet<_> = self
            .routes
            .values()
            .flat_map(graph::Routes::transferred)
            .copied()
            .collect();
        let q = self.sends.iter().find(|q| {
            !transferred.contains(&q.pc) && self.catalog.terminal(q.operation).is_none()
        })?;
        Some((&q.site, self.catalog.unhandled(q.operation, &q.site)))
    }
}

impl Driver<'_> {
    pub(super) fn filler(base: Base) -> Value {
        match base {
            Base::Bool => Value::Bit(false),
            Base::Int => Value::Num(0.into()),
            Base::Rat => Value::Rat(Rational::from_integer(0.into())),
            Base::Float => Value::float(0.0),
            Base::Str => Value::Text("".into()),
        }
    }

    fn emit_control(&mut self, op: Control) {
        self.steps.push(Step::Handler(Box::new(op)));
    }

    // A typed initializer for the solver. Its only writer at execution
    // time is the corresponding VM transfer, so it has no Eval step.
    pub(super) fn transfer_cell(&mut self, ty: Expr) -> usize {
        let id = self.cells.len();
        self.cells.push(ty);
        self.publish.push(Event::Private);
        id
    }

    fn fresh_port(&mut self, ty: Ty) -> Port {
        let base = match ty {
            Ty::Path(_) | Ty::Bytes(_) | Ty::Handle(..) => Base::Int,
            Ty::Request(_) | Ty::NetResult(_) => return self.net_reply(ty),
            Ty::SystemResult(op, _) => return self.system_reply(op),
            Ty::IoResult(op) => return self.file_reply(op),
            Ty::Metadata(_) => return self.metadata_reply(),
            Ty::ProductReply(_)
            | Ty::Nominal(_)
            | Ty::NominalReply(_)
            | Ty::UnresolvedReply
            | Ty::Packet(_) => {
                unreachable!("packet layouts are selected from visible sends")
            }
            Ty::Never => return Port::Never,
            Ty::Param(_) => return Port::Pending(self.pending(lists::center(&[]))),
            Ty::Unit | Ty::Local(_) => return Port::Unit,
            Ty::Scalar(b) | Ty::List(b) | Ty::Record(_, b) => b,
        };
        let example = Expr::Literal(Self::filler(base));
        if matches!(ty, Ty::List(_) | Ty::Path(_) | Ty::Bytes(_)) {
            let i = self.fixed_list_slot(example, base);
            Port::Sequence(i)
        } else {
            Port::Scalar(self.transfer_cell(example), ScalarTag::Exact(base))
        }
    }

    fn port(&mut self, value: Data, site: &Node) -> Check<Port> {
        match value {
            Data::Tuple(t) if t.is_empty() => Ok(Port::Unit),
            v @ (Data::Tuple(_) | Data::Columns(_) | Data::Range(_) | Data::Record(..)) => {
                let Port::Closure(i) = self.close_value(v, site)? else {
                    return Err(mismatch(site));
                };
                Ok(Port::Product(i))
            }
            Data::Never(_) => Ok(Port::Never),
            Data::Sequence(i) => Ok(Port::Sequence(i)),
            Data::Pending(i) => Ok(Port::Pending(i)),
            Data::Closure(i) => Ok(Port::Closure(i)),
            Data::Choice(i) => Ok(Port::Choice(i)),
            v @ Data::Restricted(..) if let Some(p) = self.return_alias(&v) => Ok(p),
            Data::Variant(i, None) => Ok(Port::Variant(i)),
            Data::Variant(i, _) if self.data_tree(i).is_some() => Ok(Port::Variant(i)),
            Data::Variant(i, origin) => {
                let value = self.dispatch_variant(i, origin, site, |_, v| Ok(v))?;
                self.port(value, site)
            }
            Data::Abstract(_) => Err(mismatch(site)),
            mut v @ Data::Symbol(..) => {
                self.box_functions(&mut v, site)?;
                self.close_value(v, site)
            }
            f if f.dispatchable() => self.close_value(f, site),
            Data::Scalar(b, e) => Ok(Port::Scalar(self.slot(e), ScalarTag::Exact(b))),
            Data::Inferred(e, b) => Ok(Port::Scalar(self.slot(e), ScalarTag::Upper(b))),
            _ => Err(unsupported(site)),
        }
    }

    fn reply_field(&self, id: usize, site: &Node) -> Check<(&str, &str)> {
        let (owner, layout) = self
            .attached
            .layout_by_id(id)
            .ok_or_else(|| mismatch(site))?;
        let Some([(name, _)]) = layout.fields.as_deref() else {
            return Err(mismatch(site));
        };
        Ok((owner, name))
    }

    fn typed_port(&mut self, value: Data, ty: Ty, site: &Node) -> Check<Port> {
        if matches!(value, Data::Never(_)) {
            return Ok(Port::Never);
        }
        match ty {
            Ty::Path(_) => self.path_input(value, site),
            Ty::Handle(_, name) => {
                self.net_field(value, name, "handle", Ty::Scalar(Base::Int), site)
            }
            Ty::Bytes(_) => self.net_field(value, text::BYTES, "data", Ty::List(Base::Int), site),
            Ty::Request(_) | Ty::NetResult(_) => self.net_answer(ty, value, site),
            Ty::SystemResult(op, _) => self.system_answer(op, value, site),
            Ty::IoResult(op) => self.file_answer(op, value, site),
            Ty::Metadata(_) => self.metadata_answer(value, site),
            Ty::ProductReply(id) => self.product_answer(ReplyProduct::Structural(id), value, site),
            Ty::NominalReply(id) => self.product_answer(ReplyProduct::Nominal(id), value, site),
            Ty::UnresolvedReply => unreachable!("resolve operation signatures before use"),
            Ty::Nominal(id) => {
                if !matches!(&value, Data::Record(Some(owner), _) if self.attached.layouts.get(owner).is_some_and(|layout| layout.id == id))
                {
                    return Err(mismatch(site));
                }
                self.port(value, site)
            }
            Ty::Packet(id) => self.packet(id, value, site),
            Ty::Record(id, base) => {
                let Data::Record(Some(owner), fields) = value else {
                    return Err(mismatch(site));
                };
                let (expected, field) = self.reply_field(id, site)?;
                if owner != expected {
                    return Err(mismatch(site));
                }
                let value = fields.get(field).ok_or_else(|| mismatch(site))?.clone();
                self.typed_port(value, Ty::Scalar(base), site)
            }
            Ty::Local(i) if matches!(value, Data::Abstract(j) if i == j) => Ok(Port::Unit),
            Ty::Param(_) => match value {
                Data::Sequence(_) | Data::Pending(_) | Data::Scalar(..) | Data::Inferred(..) => {
                    self.port(value, site)
                }
                _ => Err(unsupported(site)),
            },
            Ty::Unit if matches!(value,Data::Tuple(ref t) if t.is_empty()) => Ok(Port::Unit),
            Ty::List(b) => {
                let Data::Sequence(i) = self.list_input(value) else {
                    return Err(mismatch(site));
                };
                self.pin_list(i, b, site).map(Port::Sequence)
            }
            Ty::Scalar(b) => {
                let (from, expr) = self.scalar_input(value, site).scalar(site)?;
                let expr = if from == Some(b) {
                    expr
                } else {
                    Expr::Ascribe(Union::atom(b), Box::new(expr))
                };
                Ok(Port::Scalar(self.slot(expr), ScalarTag::Exact(b)))
            }
            _ => Err(mismatch(site)),
        }
    }

    fn copy_port(&mut self, kind: Port, ty: Expr) -> Port {
        if let Port::Pending(i) = kind {
            let to = self.pending_transfer(i, ty);
            self.list_links.push((i, to));
            Port::Pending(to)
        } else if let Port::Sequence(i) = kind {
            let to = self.list_slot(ty);
            self.list_links.push((i, to));
            Port::Sequence(to)
        } else {
            // Provisional copies used by recursive sites may later widen.
            Port::Scalar(self.transfer_cell(ty), ScalarTag::Upper(None))
        }
    }

    pub(super) fn perform(
        &mut self,
        env: &Env,
        operation: usize,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        if self.effects.in_box {
            if let Some(&query) = self.effects.catalog.layout.get(&operation) {
                return self.layout_query(query, arg, site);
            }
            return Err(self.effects.catalog.unhandled(operation, site));
        }
        if let Some((index, action)) = self.junction_target(env, operation) {
            return self.junction_operation(index, action, arg, site);
        }
        let host = self.effects.catalog.terminal(operation);
        if let Some((start, line)) = self.effects.catalog.print_job
            && (operation == start || operation == line)
        {
            let text = self.scalar_input(arg, site).require(Base::Str, site)?;
            self.push(
                text,
                if operation == start {
                    Event::Destination
                } else {
                    Event::Command
                },
            );
            return Ok(Data::unit());
        }
        if host == Some(HostOp::Write) && !self.effects.intercept_output {
            // ScriptHost.direct. The only possible consumer is the host.
            let e = self.scalar_input(arg, site).require(Base::Str, site)?;
            self.push(e, Event::Write);
            return Ok(Data::unit());
        }
        let sig = &self.effects.catalog.ops[operation];
        let (input, output, parent) = (sig.input, sig.output, sig.mark.parent);
        let arg = sig.payload.cross(
            env,
            arg,
            self.casts.module(site),
            &mut self.effects.crossings,
        );
        if let Some(action) = self.effects.testing.get(&operation).cloned()
            && !self.effects.active.iter().any(|id| {
                self.effects.parents[id].contains(&parent) && env.visible.admits(*id, parent)
            })
        {
            let arg = self.checked_payload(operation, arg, site)?;
            return match action {
                None => Ok(Data::unit()),
                Some(check) => self.supply(env, check, arg, site),
            };
        }
        if self
            .effects
            .manuscript
            .as_ref()
            .is_some_and(|m| m.emit == Some(operation))
            && !self.effects.active.iter().any(|id| {
                self.effects.parents[id].contains(&parent) && env.visible.admits(*id, parent)
            })
        {
            return self.send_chapter(env, arg, site);
        }
        // ScriptEcho.compile. The only available inhabitant of a fresh
        // local answer type is the matching payload. Freeze that value
        // before dispatch. No arm can inspect it or supply a replacement.
        let mut frozen = None;
        let payload = if matches!(input, Ty::Local(_)) && !matches!(arg, Data::Never(_)) {
            let value = self.snapshot(&arg, site)?;
            if input == output {
                frozen = Some(value);
            }
            Port::Unit
        } else if matches!((input, output), (Ty::Param(_), Ty::Never)) {
            // Abortive operations carry their value in one direction.
            // Retain the actual layout even when it has no scalar pin.
            self.port(arg, site)?
        } else {
            self.typed_port(arg, input, site)?
        };
        if matches!(payload, Port::Never) {
            return Ok(Data::Never(None));
        }
        if self
            .effects
            .manuscript
            .as_ref()
            .is_some_and(|m| m.get == operation)
            && !self.effects.active.iter().any(|id| {
                self.effects.parents[id].contains(&parent) && env.visible.admits(*id, parent)
            })
        {
            let position = self
                .link
                .and_then(|l| l.manuscript(env.position))
                .ok_or_else(|| error(site, Cause::Unknown("manuscript".into())))?;
            return Ok(Data::Manuscript(position));
        }
        let reply = match output {
            Ty::ProductReply(id) => self.product_reply(ReplyProduct::Structural(id), site)?,
            Ty::NominalReply(id) => self.product_reply(ReplyProduct::Nominal(id), site)?,
            _ => self.fresh_port(output),
        };
        // Use the very same recipe for a read fulfilled by the terminal
        // provider as for a read resumed by an ordinary source handler.
        let host = if let Some(HostOp::Hdf5(Hdf5Op::Read, _)) = host {
            let Port::Product(slot) = reply else {
                return Err(unsupported(site));
            };
            let tag = self
                .effects
                .closures
                .get(&slot)
                .and_then(|cases| cases.first())
                .ok_or_else(|| unsupported(site))?
                .tag;
            Some(HostOp::Hdf5(Hdf5Op::Read, Some(tag)))
        } else {
            host
        };
        // A delimiter can capture a continuation even when it handles
        // another family. Record its visibility for this occurrence now:
        // a later resumer can introduce handlers of any family.
        #[cfg(test)]
        let origin = callback::certificate::send_inputs(&self.effects, &env.visible, parent);
        let hidden: Arc<[_]> = self
            .effects
            .active
            .iter()
            .filter(|id| !env.visible.admits(**id, parent))
            .copied()
            .collect();
        let ports =
            self.effects
                .ports
                .request(&self.effects.catalog.ops[operation], payload, reply);
        let protected = env.visible.protection(parent);
        self.effects.sends.push(Occurrence {
            protected: protected.clone(),
            assumed_by: None,
            packet: match input {
                Ty::Packet(_) | Ty::Nominal(_) => payload.slot().map(PacketPort::Variant),
                Ty::Param(_) => payload.packet(),
                _ => None,
            },
            ports,
            operation,
            hidden: hidden.clone(),
            pc: self.steps.len(),
            before: graph::Before::default(),
            origin: None,
            site: site.clone(),
        });
        // Only the runtime crosses recursive return frames. Keep
        // their addresses out of the static handler row.
        let hidden = {
            let mut denied = self.effects.denied_callers(env, parent).peekable();
            if denied.peek().is_some() {
                hidden.iter().copied().chain(denied).collect()
            } else {
                hidden
            }
        };
        if matches!(
            host,
            Some(
                HostOp::Arguments(_)
                    | HostOp::Rows(_)
                    | HostOp::Hdf5(..)
                    | HostOp::ReadStream(_)
                    | HostOp::System(..)
                    | HostOp::Window
                    | HostOp::Resource
                    | HostOp::Clock
                    | HostOp::File(..)
                    | HostOp::Metadata(_)
                    | HostOp::Listen(_)
                    | HostOp::Port
                    | HostOp::Accept(_)
                    | HostOp::Respond(_)
            )
        ) {
            let (location, application) = host::Location::application(site);
            if let Some(capture) = &mut self.cps {
                capture.host_call(
                    application.unwrap_or_else(|| site.clone()),
                    location.clone(),
                );
            }
            self.effects.host_sites.insert(self.steps.len(), location);
        }
        self.emit_control(Control::Perform(Send {
            evidence: None,
            #[cfg(test)]
            origin,
            protected,
            installations: env.visible.installations(parent).into(),
            operation,
            host,
            hidden,
            payload: payload.slot(),
            reply: reply.slot(),
        }));
        if matches!(output, Ty::Local(_)) {
            // A local result with no matching input cannot be resumed.
            return Ok(frozen.unwrap_or(Data::Never(None)));
        }
        if let Ty::Record(id, base) = output {
            let (owner, field) = self.reply_field(id, site)?;
            let record = Fields::from([(field.to_owned(), reply.data(Some(Ty::Scalar(base))))]);
            return Ok(Data::Record(Some(owner.to_owned()), Rc::new(record)));
        }
        self.open_result(reply, Some(output), site)
    }

    pub(super) fn resume(
        &mut self,
        env: &Env,
        k: &Resumption,
        arg: Data,
        install: Option<reply::Install>,
        site: &Node,
    ) -> Check<Data> {
        let wrap = install.is_some();
        let reply::Install {
            args,
            begin,
            context,
        } = install.unwrap_or_default();
        let answer = self.typed_port(arg, k.reply, site)?;
        if matches!(answer, Port::Never) && begin.is_none() {
            return Ok(Data::Never(None));
        }
        self.effects.ports.answer(k, answer);
        let expected = if wrap { k.wrapped } else { k.raw };
        let forward = wrap
            && k.forward_tail
                .as_ref()
                .is_some_and(|sites| sites.contains(site));
        let dest = match expected {
            // No normal return has seeded the handler result yet. A
            // non-tail consumer constrains its layout before the final join.
            Port::Never if wrap && !forward => {
                let id = self.pending(lists::center(&[]));
                self.effects.recursive.entry(k.owner).or_default().push(id);
                Port::Pending(id)
            }
            Port::Scalar(i, _) | Port::Sequence(i) | Port::Pending(i) => {
                let next = self.copy_port(expected, Expr::Read(i + 1));
                let id = next.slot().ok_or_else(|| mismatch(site))?;
                if wrap {
                    self.effects.recursive.entry(k.owner).or_default().push(id);
                }
                // A bare resumption has the already closed action type.
                if let Port::Scalar(_, tag) = expected
                    && !wrap
                {
                    Port::Scalar(id, tag)
                } else {
                    next
                }
            }
            Port::Product(i) | Port::Variant(i) => {
                let to = self.copy_closure(i, site)?;
                if wrap {
                    self.effects.recursive.entry(k.owner).or_default().push(to);
                }
                if matches!(expected, Port::Product(_)) {
                    Port::Product(to)
                } else {
                    Port::Variant(to)
                }
            }
            Port::Choice(i) => {
                let to = self.copy_closure(i, site)?;
                if wrap {
                    self.effects.recursive.entry(k.owner).or_default().push(to);
                }
                Port::Choice(to)
            }
            Port::Closure(i) => {
                // Direct tail transfers never inspect this provisional
                // table. Bare resumptions use only the raw action sites.
                if wrap && !forward {
                    self.effects.returns.open(i, site)?;
                }
                Port::Closure(self.copy_closure(i, site)?)
            }
            x => x,
        };
        let hidden;
        let pc = self.steps.len();
        let between: Arc<[_]> = self
            .effects
            .active
            .iter()
            .copied()
            .chain(self.effects.callers())
            .filter(|&id| id > k.owner)
            .map(|id| env.visible.intervening(id))
            .collect();
        if let Some(entry) = begin {
            self.steps[entry] = Step::Handler(Box::new(Control::BeginReply {
                end: pc,
                passage: self.effects.passage(k.owner, &between, &env.visible),
            }));
        }
        if wrap {
            // The rest of the action crossed the parameters of the handler.
            // Delimiters of this arm see it no better than a bare shot's.
            let shot = self.effects.shot(k, env, pc);
            let row = k.suffix.wrapped.as_ref().unwrap_or(&k.suffix.bare);
            let mut row = row.to_vec();
            self.effects.leave_reply(k.owner, &mut row);
            let mut denied = shot.route(&self.effects.catalog, &mut row);
            shot.restrict(&self.effects.catalog, &mut denied);
            hidden = denied;
            if k.suffix.wrapped.is_some() {
                self.effects.sends.extend(row);
            } else {
                self.effects
                    .routes
                    .entry(k.owner)
                    .or_default()
                    .wraps
                    .push((pc, k.operation));
            }
        } else {
            let shot = self.effects.shot(k, env, pc);
            let mut row = k.suffix.bare.to_vec();
            hidden = shot.route(&self.effects.catalog, &mut row);
            self.effects.sends.extend(row);
            if k.source.is_some()
                && let Some(routes) = self.effects.routes.get_mut(&k.owner)
            {
                routes.publish(k.operation);
            }
            if k.source.is_none() && self.effects.parents.contains_key(&k.owner) {
                self.effects.note_shot(k, shot);
            }
        }
        // On a normal return visit the scalar block before Yield.
        // After the wrapped call returns, skip the entire block.
        let after = if let Some(expr) = context {
            let Port::Scalar(to, _) = k.raw else {
                return Err(unsupported(site));
            };
            self.steps.push(Step::Jump(pc));
            let from = self.slot(expr);
            self.steps.push(Step::Set { to, from });
            self.steps.push(Step::Jump(k.yield_pc));
            Some(After::new(self.steps.len()))
        } else {
            None
        };
        let control = Control::Resume {
            owner: k.owner,
            source: k.source,
            between,
            hidden: hidden.into_iter().collect(),
            answer: answer.slot(),
            dest: dest.slot(),
            wrap,
            after,
            args,
        };
        if after.is_some() {
            self.steps[pc] = Step::Handler(Box::new(control));
        } else {
            self.emit_control(control);
        }
        // Forward the whole slot without opening the product or closure.
        // The caller opens it after the final join of all returning arms.
        if forward {
            if matches!(expected, Port::Never) {
                self.effects
                    .forwards
                    .entry(k.owner)
                    .or_default()
                    .push((pc, self.steps.len()));
            }
            self.emit_control(Control::Finish {
                owner: k.owner,
                result: dest.slot(),
            });
            return Ok(Data::Never(None));
        }
        self.open_result(dest, None, site)
    }

    pub(super) fn catch(&mut self, env: &Env, expr: &Node) -> Check<Data> {
        let (body, spec, parents) = if self.depth != 0
            && let Some(plan) = self.branches.as_ref().and_then(|t| t.catches.get(expr))
        {
            #[cfg(test)]
            control::branches::CATCH_HITS.update(|n| n + 1);
            (
                plan.body.clone(),
                Rc::new(Template::inline(plan.arms.clone())),
                plan.parents.clone(),
            )
        } else {
            let [target, block] = children(expr, [K::CatchScrutinee, K::CatchBlock])?;
            let spec = Rc::new(self.effects.catalog.arms(&block, &Permission::Glob)?);
            let body = one(&target, K::OperatorChain)?;
            let parents = self.handler_parents(&spec);
            if self.depth != 0
                && let Some(plans) = &mut self.branches
            {
                plans.catches.insert(
                    expr.clone(),
                    Catch {
                        body: body.clone(),
                        arms: spec.arms.clone(),
                        parents: parents.clone(),
                    },
                );
            }
            (body, spec, parents)
        };
        self.install_with_parents(env, env.clone(), spec, parents, expr, |d, e| {
            d.expr(e, &body)
        })
    }
}

impl Port {
    fn packet(self) -> Option<PacketPort> {
        match self {
            Self::Unit => Some(PacketPort::Unit),
            Self::Product(i) => Some(PacketPort::Product(i)),
            Self::Closure(i) => Some(PacketPort::Closure(i)),
            Self::Variant(i) => Some(PacketPort::Variant(i)),
            _ => None,
        }
    }

    fn scalar_tag(self) -> ScalarTag {
        match self {
            Self::Scalar(_, tag) => tag,
            _ => ScalarTag::Upper(None),
        }
    }

    fn slot(self) -> Option<usize> {
        if let Self::Scalar(i, _)
        | Self::Sequence(i)
        | Self::Pending(i)
        | Self::Closure(i)
        | Self::Variant(i)
        | Self::Product(i)
        | Self::Choice(i) = self
        {
            Some(i)
        } else {
            None
        }
    }
    fn data(self, ty: Option<Ty>) -> Data {
        match self {
            Self::Unit => match ty {
                Some(Ty::Local(i)) => Data::Abstract(i),
                _ => Data::unit(),
            },
            Self::Never => Data::Never(None),
            Self::Sequence(i) if matches!(ty, Some(Ty::Bytes(_))) => net::bytes(i),
            Self::Sequence(i) if matches!(ty, Some(Ty::Path(_))) => file::path(i),
            Self::Sequence(i) => Data::Sequence(i),
            Self::Pending(i) => Data::Pending(i),
            Self::Closure(i) => Data::Closure(i),
            Self::Variant(i) | Self::Product(i) => Data::Variant(i, None),
            Self::Choice(i) => Data::Choice(i),
            Self::Scalar(i, tag) => match ty {
                Some(Ty::Handle(_, name)) => net::handle(name, i),
                Some(Ty::Scalar(b)) => Data::Scalar(b, Expr::Read(i + 1)),
                _ => tag.data(Expr::Read(i + 1)),
            },
        }
    }
}
