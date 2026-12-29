//! std::io::net. A user resumption and a terminal host reply use identical
//! record and result layouts. Only the declaring act acquires host operations.
use super::*;
use crate::recursive::branch::handlers::{Closing, Source};

pub(super) const MODULE: &str = "std::io::net";
pub(super) const LISTENER: &str = "std::io::net::listener";
pub(super) const SLOT: &str = "std::io::net::respond_slot";
pub(super) const ERROR: &str = "std::io::net::net_err";
const META: &str = "std::io::net::request_meta";
const REQUEST: &str = "std::io::net::request";
const ERRORS: [&str; 6] = [
    "unreachable",
    "refused",
    "already_bound",
    "closed",
    "timeout",
    "failed",
];

pub(super) fn handle_ty(types: &attached::Catalog, name: &'static str, site: &Node) -> Check<Ty> {
    let layout = types.layouts.get(name).ok_or_else(|| unsupported(site))?;
    if !matches!(layout.fields.as_deref(),Some([(key,attached::Column::Fixed(Base::Int))]) if key=="handle")
    {
        return Err(unsupported(site));
    }
    Ok(Ty::Handle(layout.id, name))
}

pub(super) fn output(result: &Node, types: &attached::Catalog) -> Check<Ty> {
    match identifier(result)?.as_str() {
        "int" if result.first_child().is_none() => Ok(Ty::Scalar(Base::Int)),
        "request" if result.first_child().is_none() => Ok(Ty::Request(
            types
                .layouts
                .get(REQUEST)
                .ok_or_else(|| unsupported(result))?
                .id,
        )),
        "result" => {
            let [ok, err] = children(result, [K::TypeApplyArgument, K::TypeApplyArgument])?;
            let arg = |t: &Node| {
                let name = one(t, K::TypeExpression)?;
                if name.first_child().is_some() {
                    return Err(unsupported(t));
                }
                identifier(&name)
            };
            if arg(&err)? != "net_err" {
                return Err(unsupported(result));
            }
            let item = match arg(&ok)?.as_str() {
                "listener" => Some(
                    types
                        .layouts
                        .get(LISTENER)
                        .ok_or_else(|| unsupported(result))?
                        .id,
                ),
                "unit" => None,
                _ => return Err(unsupported(result)),
            };
            Ok(Ty::NetResult(item))
        }
        _ => Err(unsupported(result)),
    }
}

fn record<const N: usize>(owner: &str, fields: [(&str, Data); N]) -> Data {
    Data::Record(
        Some(owner.into()),
        Rc::new(Fields::from(fields.map(|(k, v)| (k.to_owned(), v)))),
    )
}

pub(super) fn handle(owner: &'static str, index: usize) -> Data {
    record(
        owner,
        [("handle", Data::Scalar(Base::Int, Expr::Read(index + 1)))],
    )
}

pub(in super::super) fn bytes(index: usize) -> Data {
    record(text::BYTES, [("data", Data::Sequence(index))])
}

pub(super) struct Replies {
    errors: Vec<usize>,
    listen: Layout,
    accept: Layout,
    respond: Layout,
}

impl Replies {
    fn layout(&self, ty: Ty) -> &Layout {
        match ty {
            Ty::NetResult(Some(_)) => &self.listen,
            Ty::NetResult(None) => &self.respond,
            Ty::Request(_) => &self.accept,
            _ => unreachable!("checked network reply"),
        }
    }
}

pub(super) struct Layout {
    pub(super) cases: Rc<[escape::Alternative]>,
    pub(super) fields: Vec<Vec<Source>>,
}

impl Driver<'_> {
    pub(super) fn reply_layout<const N: usize>(
        &mut self,
        bodies: [Data; N],
        site: &Node,
    ) -> Check<(Layout, [usize; N])> {
        let mut tags = [0; N];
        let mut cases = Vec::new();
        let mut fields = Vec::new();
        for (tag, mut body) in tags.iter_mut().zip(bodies) {
            let layout = Self::capture_layout(&mut body, site)?;
            fields.push(layout.clone());
            *tag = self.steps.len();
            self.emit_control(Control::Closing(Closing::Recipe { layout }));
            cases.push(escape::Alternative {
                tag: *tag,
                other: Vec::new(),
                body,
            });
        }
        Ok((
            Layout {
                cases: cases.into(),
                fields,
            },
            tags,
        ))
    }

    fn net_result(
        &mut self,
        item: Data,
        errors: &[usize],
        site: &Node,
    ) -> Check<(Layout, [usize; 7])> {
        let bodies = std::array::from_fn(|i| {
            if i == 0 {
                return Tag::Ok(None).build(item.clone());
            }
            let id = errors[i - 1];
            let ty = self.effects.catalog.ops[id].input;
            let arg = self.fresh_port(ty).data(Some(ty));
            Tag::Err.build(self.effects.catalog.constructor(id, arg))
        });
        self.reply_layout(bodies, site)
    }

    pub(in super::super) fn prepare_net(&mut self, site: &Node) -> Check<()> {
        let operation = |family, label| {
            self.effects
                .catalog
                .operation(family, label, site)?
                .ok_or_else(|| unsupported(site))
        };
        let listen = operation("std::io::net::net", "listen")?;
        let port = operation("std::io::net::net", "port")?;
        let accept = operation("std::io::net::server", "accept")?;
        let respond = operation("std::io::net::server", "respond")?;
        let errors = ERRORS
            .iter()
            .map(|name| operation(ERROR, name))
            .collect::<Check<Vec<_>>>()?;
        let listener = handle_ty(&self.attached, LISTENER, site)?;
        let meta = handle_ty(&self.attached, META, site)?;
        let slot = handle_ty(&self.attached, SLOT, site)?;
        let bytes = Ty::Bytes(self.attached.layouts[text::BYTES].id);
        let signatures = &self.effects.catalog.ops;
        let pair = |op: usize| (signatures[op].input, signatures[op].output);
        let integer = Ty::Scalar(Base::Int);
        if pair(listen)
            != (
                integer,
                Ty::NetResult(Some(self.attached.layouts[LISTENER].id)),
            )
            || pair(port) != (listener, integer)
            || pair(accept) != (listener, Ty::Request(self.attached.layouts[REQUEST].id))
            || pair(respond) != (Ty::Packet(respond), Ty::NetResult(None))
        {
            return Err(unsupported(site));
        }
        for (&id, label) in errors.iter().zip(ERRORS) {
            let expected = if matches!(label, "closed" | "timeout") {
                Ty::Unit
            } else {
                Ty::Scalar(Base::Str)
            };
            if signatures[id].input != expected {
                return Err(unsupported(site));
            }
            self.effects
                .catalog
                .hosts
                .insert(id, HostOp::NetRaise(label));
        }
        let value = self.fresh_port(listener).data(Some(listener));
        let (listen_reply, listen_tags) = self.net_result(value, &errors, site)?;
        let (respond_reply, respond_tags) = self.net_result(Data::unit(), &errors, site)?;
        let request = record(
            REQUEST,
            [
                ("meta", self.fresh_port(meta).data(Some(meta))),
                ("payload", self.fresh_port(bytes).data(Some(bytes))),
                ("slot", self.fresh_port(slot).data(Some(slot))),
            ],
        );
        let (accept_reply, [tag]) = self.reply_layout([request], site)?;
        self.effects.catalog.hosts.extend([
            (listen, HostOp::Listen(listen_tags)),
            (port, HostOp::Port),
            (accept, HostOp::Accept(tag)),
            (respond, HostOp::Respond(respond_tags)),
        ]);
        self.effects.net = Some(Box::new(Replies {
            errors,
            listen: listen_reply,
            respond: respond_reply,
            accept: accept_reply,
        }));
        Ok(())
    }

    pub(super) fn net_reply(&mut self, ty: Ty) -> Port {
        let i = self.opaque(Kind::Closure);
        let layout = self.effects.net.as_ref().unwrap().layout(ty);
        self.effects.closures.insert(i, layout.cases.clone());
        if matches!(ty, Ty::Request(_)) {
            Port::Product(i)
        } else {
            Port::Variant(i)
        }
    }

    pub(super) fn net_field(
        &mut self,
        value: Data,
        name: &str,
        field: &str,
        ty: Ty,
        site: &Node,
    ) -> Check<Port> {
        let Data::Record(Some(owner), fields) = value else {
            return Err(mismatch(site));
        };
        if owner != name {
            return Err(mismatch(site));
        }
        self.typed_port(
            fields.get(field).ok_or_else(|| mismatch(site))?.clone(),
            ty,
            site,
        )
    }

    pub(super) fn net_answer(&mut self, ty: Ty, value: Data, site: &Node) -> Check<Port> {
        let mut parts = Vec::new();
        let index = match (ty, value) {
            (Ty::Request(_), Data::Record(Some(owner), fields)) if owner == REQUEST => {
                for (key, field) in [
                    ("meta", handle_ty(&self.attached, META, site)?),
                    ("payload", Ty::Bytes(self.attached.layouts[text::BYTES].id)),
                    ("slot", handle_ty(&self.attached, SLOT, site)?),
                ] {
                    let data = fields.get(key).ok_or_else(|| mismatch(site))?.clone();
                    parts.push(
                        self.typed_port(data, field, site)?
                            .slot()
                            .ok_or_else(|| mismatch(site))?,
                    );
                }
                0
            }
            (Ty::NetResult(_), Data::Variant(i, origin)) => {
                let result = self.dispatch_variant(i, origin, site, |d, v| {
                    Ok(d.net_answer(ty, v, site)?.data(None))
                })?;
                return self.port(result, site);
            }
            (Ty::NetResult(ok), Data::Symbol(Tag::Ok(_), Some(v))) => {
                let field = ok.map_or(Ty::Unit, |id| Ty::Handle(id, LISTENER));
                parts.extend(self.typed_port((*v).clone(), field, site)?.slot());
                0
            }
            (Ty::NetResult(_), Data::Symbol(Tag::Err, Some(v))) => {
                let Data::Symbol(Tag::Error(id), arg) = v.as_ref() else {
                    return Err(mismatch(site));
                };
                let position = self
                    .effects
                    .net
                    .as_ref()
                    .unwrap()
                    .errors
                    .iter()
                    .position(|i| i == id)
                    .ok_or_else(|| mismatch(site))?;
                let data = arg.as_deref().cloned().unwrap_or_else(Data::unit);
                parts.extend(
                    self.typed_port(data, self.effects.catalog.ops[*id].input, site)?
                        .slot(),
                );
                1 + position
            }
            _ => return Err(mismatch(site)),
        };
        let layout = self.effects.net.as_ref().unwrap().layout(ty);
        let tag = layout.cases[index].tag;
        let targets = &layout.fields[index];
        if targets.len() != parts.len() {
            return Err(mismatch(site));
        }
        for (&target, from) in targets.iter().zip(parts) {
            let Source::Cell(to) = target else {
                return Err(mismatch(site));
            };
            self.steps.push(Step::Set { to, from });
        }
        let port = self.net_reply(ty);
        self.emit_control(Control::Closing(Closing::Make {
            tag,
            to: port.slot().unwrap(),
        }));
        Ok(port)
    }
}
