//! Ordinary script control flow, §5.2–5.5. The argument of a handler
//! runs inside the delimiter. Its arms and unwrapped continuations do not.
use super::super::{children, declarations, expressions::strip};
use super::*;
use crate::{
    effect::{Mark, call::Permission},
    recursive::branch::{
        Rational,
        handlers::{Clause, Code, Op as Control, Send},
    },
};

mod callback;
pub(super) use callback::{Callback, Visibility};
mod catalog;
mod emit;
mod errors;
pub(super) use errors::Tag;
mod escape;
mod graph;
mod late;
mod local;
mod methods;
pub(super) use methods::Receiver;
mod packet;
use packet::Payload;
mod ports;
mod recursive;
mod shared;
mod tail;
mod thunk;
pub(super) use catalog::{Catalog, Template};

#[derive(Default)]
pub(super) struct Effects {
    pub catalog: Catalog,
    ports: ports::Ports,
    pub(super) next_local: usize,
    active: Vec<usize>,
    parents: HashMap<usize, Rc<Vec<u64>>>,
    closures: HashMap<usize, Rc<[escape::Alternative]>>,
    origins: HashMap<usize, usize>,
    families: std::collections::HashSet<usize>,
    calling: Vec<thunk::Call>,
    tails: Vec<tail::Loop>,
    shared: Vec<shared::Entry>,
    deferred: Vec<(usize, usize)>,
    sends: Vec<Occurrence>,
    recursive: HashMap<usize, Vec<usize>>,
    routes: HashMap<usize, graph::Routes>,
}

#[derive(Clone)]
struct Occurrence {
    packet: Option<usize>,
    ports: ports::Ends,
    operation: usize,
    hidden: Arc<[usize]>,
    pc: usize,
    before: graph::Before,
    origin: Option<graph::Origin>,
    site: Node,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ty {
    Packet(usize),
    Local(usize),
    Param(usize),
    Unit,
    Scalar(Base),
    List(Base),
    Never,
}

#[derive(Clone, Copy)]
enum Port {
    Unit,
    Scalar(usize),
    Sequence(usize),
    Pending(usize),
    Closure(usize),
    Variant(usize),
    Product(usize),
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
    wrapped: Port,
    suffix: graph::Suffix,
}

impl Effects {
    pub fn closed(&self) -> Check<()> {
        if let Some(q) = self.sends.first() {
            return Err(error(
                &q.site,
                Cause::Unhandled(self.catalog.ops[q.operation].mark.clone()),
            ));
        }
        Ok(())
    }
}

impl Driver<'_> {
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
            Ty::Packet(_) => unreachable!("packet layouts are selected from visible sends"),
            Ty::Never => return Port::Never,
            Ty::Param(_) => return Port::Pending(self.pending(lists::center(&[]))),
            Ty::Unit | Ty::Local(_) => return Port::Unit,
            Ty::Scalar(b) | Ty::List(b) => b,
        };
        let example = Expr::Literal(match base {
            Base::Bool => Value::Bit(false),
            Base::Int => Value::Num(0.into()),
            Base::Rat => Value::Rat(Rational::from_integer(0.into())),
            Base::Float => Value::float(0.0),
            Base::Str => Value::Text("".into()),
        });
        if matches!(ty, Ty::List(_)) {
            let i = self.list_slot(example);
            self.list_writers.insert(i, lists::Writer::Fixed(base));
            Port::Sequence(i)
        } else {
            Port::Scalar(self.transfer_cell(example))
        }
    }

    fn port(&mut self, value: Data, site: &Node) -> Check<Port> {
        match value {
            Data::Tuple(t) if t.is_empty() => Ok(Port::Unit),
            v @ (Data::Tuple(_) | Data::Columns(_)) => {
                let Port::Closure(i) = self.close_value(v, site)? else {
                    return Err(mismatch(site));
                };
                Ok(Port::Product(i))
            }
            Data::Never(_) => Ok(Port::Never),
            Data::Sequence(i) => Ok(Port::Sequence(i)),
            Data::Pending(i) => Ok(Port::Pending(i)),
            Data::Closure(i) => Ok(Port::Closure(i)),
            Data::Variant(i, None) => Ok(Port::Variant(i)),
            Data::Variant(i, origin) => {
                let value = self.dispatch_variant(i, origin, site, |_, v| Ok(v))?;
                self.port(value, site)
            }
            Data::Abstract(_) => Err(mismatch(site)),
            mut v @ Data::Symbol(..) => {
                self.box_functions(&mut v, site)?;
                self.close_value(v, site)
            }
            f if f.callable() => self.close_value(f, site),
            Data::Scalar(_, e) | Data::Inferred(e) => Ok(Port::Scalar(self.slot(e))),
            _ => Err(unsupported(site)),
        }
    }

    fn typed_port(&mut self, value: Data, ty: Ty, site: &Node) -> Check<Port> {
        if matches!(value, Data::Never(_)) {
            return Ok(Port::Never);
        }
        match ty {
            Ty::Packet(id) => self.packet(id, value, site),
            Ty::Local(i) if matches!(value, Data::Abstract(j) if i == j) => Ok(Port::Unit),
            Ty::Param(_) => match value {
                Data::Sequence(_) | Data::Pending(_) | Data::Scalar(..) | Data::Inferred(_) => {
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
                Ok(Port::Scalar(self.slot(expr)))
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
            Port::Scalar(self.transfer_cell(ty))
        }
    }

    pub(super) fn perform(
        &mut self,
        env: &Env,
        operation: usize,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let sig = &self.effects.catalog.ops[operation];
        let (input, output, parent) = (sig.input, sig.output, sig.mark.parent);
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
        } else {
            self.typed_port(arg, input, site)?
        };
        if matches!(payload, Port::Never) {
            return Ok(Data::Never(None));
        }
        let reply = self.fresh_port(output);
        // A callback preserves the delimiters visible at its argument
        // boundary. An inner handler with the same parent cannot steal it.
        let hidden: Arc<[_]> = self
            .effects
            .active
            .iter()
            .filter(|id| {
                self.effects.parents[id].contains(&parent) && !env.visible.admits(**id, parent)
            })
            .copied()
            .collect();
        let ports =
            self.effects
                .ports
                .request(&self.effects.catalog.ops[operation], payload, reply);
        self.effects.sends.push(Occurrence {
            packet: if matches!(input, Ty::Packet(_)) {
                payload.slot()
            } else {
                None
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
        self.emit_control(Control::Perform(Send {
            operation,
            hidden,
            payload: payload.slot(),
            reply: reply.slot(),
        }));
        if matches!(output, Ty::Local(_)) {
            // A local result with no matching input cannot be resumed.
            return Ok(frozen.unwrap_or(Data::Never(None)));
        }
        Ok(reply.data(Some(output)))
    }

    pub(super) fn resume(
        &mut self,
        env: &Env,
        k: &Resumption,
        arg: Data,
        wrap: bool,
        site: &Node,
    ) -> Check<Data> {
        let answer = self.typed_port(arg, k.reply, site)?;
        if matches!(answer, Port::Never) {
            return Ok(Data::Never(None));
        }
        self.effects.ports.answer(k, answer);
        let expected = if wrap { k.wrapped } else { k.raw };
        let dest = match expected {
            Port::Scalar(i) | Port::Sequence(i) | Port::Pending(i) => {
                let next = self.copy_port(expected, Expr::Read(i + 1));
                let id = next.slot().ok_or_else(|| mismatch(site))?;
                if wrap {
                    self.effects.recursive.entry(k.owner).or_default().push(id);
                }
                next
            }
            // A recursive join has only its normal-return alternatives
            // at this point. Do not dispatch an incomplete tag table.
            Port::Closure(_) if wrap => return Err(unsupported(site)),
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
            Port::Closure(i) => Port::Closure(self.copy_closure(i, site)?),
            x => x,
        };
        let mut hidden = std::collections::BTreeSet::new();
        let pc = self.steps.len();
        if wrap {
            if let Some(sends) = &k.suffix.wrapped {
                // Reinstallation restores the original visibility masks.
                self.effects
                    .sends
                    .extend(sends.iter().cloned().map(|mut q| {
                        q.pc = pc;
                        q
                    }));
            } else {
                self.effects
                    .routes
                    .entry(k.owner)
                    .or_default()
                    .wraps
                    .push((pc, k.operation));
            }
        } else {
            for q in k.suffix.bare.iter() {
                let parent = self.effects.catalog.ops[q.operation].mark.parent;
                hidden.extend(
                    self.effects
                        .denied_callers(env, parent)
                        .map(|id| (q.operation, id)),
                );
                let mut skip = q.hidden.to_vec();
                for &id in &self.effects.active {
                    if self.effects.parents[&id].contains(&parent)
                        && !env.visible.admits(id, parent)
                        && !skip.contains(&id)
                    {
                        hidden.insert((q.operation, id));
                        skip.push(id);
                    }
                }
                self.effects.sends.push(Occurrence {
                    pc,
                    hidden: skip.into(),
                    ..q.clone()
                });
            }
        }
        self.emit_control(Control::Resume {
            owner: k.owner,
            source: k.source,
            hidden: hidden.into_iter().collect(),
            answer: answer.slot(),
            dest: dest.slot(),
            wrap,
        });
        self.open_result(dest, None, site)
    }

    pub(super) fn catch(&mut self, env: &Env, expr: &Node) -> Check<Data> {
        let [target, block] = children(expr, [K::CatchScrutinee, K::CatchBlock])?;
        let spec = Rc::new(self.effects.catalog.arms(&block, &Permission::Glob)?);
        let body = one(&target, K::OperatorChain)?;
        self.install(env, env.clone(), spec, expr, |d, e| d.expr(e, &body))
    }

    pub(super) fn invoke_handler(
        &mut self,
        env: &Env,
        spec: Rc<Template>,
        tail: &Node,
    ) -> Check<Data> {
        if tail.kind() == K::CallTail && tail.first_child().is_none() {
            let mut local = Env::default();
            local.inherit(env);
            return self.install(env, local, spec, tail, |_, _| Ok(Data::unit()));
        }
        let arg = single(tail)?;
        if let Ok(chain) = strip(&arg) {
            let mut parts = chain.children();
            if let (Some(id), Some(actual), None) = (parts.next(), parts.next(), parts.next())
                && id.kind() == K::IdentifierExpression
                && let Some(Data::Resume(k)) = env.get(&identifier(&id)?)
                && k.source.is_none()
                && Rc::ptr_eq(&k.spec, &spec)
            {
                // Recursive application to the very continuation this
                // arm received. A runtime edge, never source unrolling.
                let arg = self.argument(&mut env.clone(), &mut &[actual][..], tail)?;
                return self.resume(env, k, arg, true, tail);
            }
        }
        if self.depth >= 64 {
            return Err(unsupported(tail));
        }
        let mut local = Env::default();
        local.inherit(env);
        self.depth += 1;
        let result = self.install(env, local, spec, tail, |d, e| d.expr(e, &arg));
        self.depth -= 1;
        result
    }
}

impl Port {
    fn slot(self) -> Option<usize> {
        if let Self::Scalar(i)
        | Self::Sequence(i)
        | Self::Pending(i)
        | Self::Closure(i)
        | Self::Variant(i)
        | Self::Product(i) = self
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
            Self::Sequence(i) => Data::Sequence(i),
            Self::Pending(i) => Data::Pending(i),
            Self::Closure(i) => Data::Closure(i),
            Self::Variant(i) | Self::Product(i) => Data::Variant(i, None),
            Self::Scalar(i) => match ty {
                Some(Ty::Scalar(b)) => Data::Scalar(b, Expr::Read(i + 1)),
                _ => Data::Inferred(Expr::Read(i + 1)),
            },
        }
    }
}
