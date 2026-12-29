//! Typed replies at the synchronous host boundary. A user resumption
//! constructs the same result alternatives as the terminal provider.
use super::*;
use crate::recursive::branch::handlers::{Closing, Source};

pub(super) const PROCESS: &str = "std::io::process";
pub(super) const HTTP: &str = "std::io::http";
const RESPONSE: &str = "std::io::http::response";
pub(super) const ENV: &str = "std::io::env";
const OUTPUT: &str = "std::io::process::output";

pub(super) fn output(path: &str, result: &Node, types: &attached::Catalog) -> Check<Ty> {
    let [ok, err] = children(result, [K::TypeApplyArgument, K::TypeApplyArgument])?;
    let ok = one(&ok, K::TypeExpression)?;
    let err = one(&err, K::TypeExpression)?;
    if identifier(result)? != "result" || err.first_child().is_some() {
        return Err(unsupported(result));
    }
    if path == ENV {
        let group = one(&ok, K::ParenthesizedTypeGroup)?;
        let option = one(&group, K::TypeExpression)?;
        let item = one(&one(&option, K::TypeApplyArgument)?, K::TypeExpression)?;
        if identifier(&option)? != "opt"
            || identifier(&item)? != "str"
            || item.first_child().is_some()
            || identifier(&err)? != "env_err"
        {
            return Err(unsupported(result));
        }
        return Ok(Ty::SystemResult(SystemOp::Environment, None));
    }
    let (op, name, shape) = match path {
        PROCESS => (SystemOp::Process, "output", OUTPUT),
        HTTP => (SystemOp::Http, "response", RESPONSE),
        _ => return Err(unsupported(result)),
    };
    if ok.first_child().is_some()
        || identifier(&ok)? != name
        || op.error().rsplit("::").next() != Some(identifier(&err)?.as_str())
    {
        return Err(unsupported(result));
    }
    let layout = types
        .layouts
        .get(shape)
        .ok_or_else(|| unsupported(result))?;
    Ok(Ty::SystemResult(op, Some(layout.id)))
}

pub(super) struct Replies {
    failure: usize,
    layout: net::Layout,
}

impl Driver<'_> {
    pub(in super::super) fn prepare_system(&mut self, path: &str, site: &Node) -> Check<()> {
        let operation = |family, label| {
            self.effects
                .catalog
                .operation(family, label, site)?
                .ok_or_else(|| unsupported(site))
        };
        let text = Ty::Scalar(Base::Str);
        let (op, id) = match path {
            ENV => {
                let id = operation("std::io::env::env", "lookup")?;
                let sig = &self.effects.catalog.ops[id];
                if sig.input != text || sig.output != Ty::SystemResult(SystemOp::Environment, None)
                {
                    return Err(unsupported(site));
                }
                (SystemOp::Environment, id)
            }
            HTTP => {
                let id = operation("std::io::http::http", "exchange")?;
                let sig = &self.effects.catalog.ops[id];
                if sig.input != Ty::Packet(id)
                    || sig.output
                        != Ty::SystemResult(
                            SystemOp::Http,
                            Some(self.attached.layouts[RESPONSE].id),
                        )
                {
                    return Err(unsupported(site));
                }
                (SystemOp::Http, id)
            }
            PROCESS => {
                let id = operation("std::io::process::process", "exec")?;
                let sig = &self.effects.catalog.ops[id];
                if sig.input != Ty::Packet(id)
                    || !sig.payload.flat_tuple(&[text, Ty::List(Base::Str)])
                    || sig.output
                        != Ty::SystemResult(
                            SystemOp::Process,
                            Some(self.attached.layouts[OUTPUT].id),
                        )
                {
                    return Err(unsupported(site));
                }
                (SystemOp::Process, id)
            }
            _ => return Err(unsupported(site)),
        };
        let failure = operation(op.error(), "failed")?;
        if self.effects.catalog.ops[failure].input != text {
            return Err(unsupported(site));
        }
        let arg = self.fresh_port(text).data(Some(text));
        let err = Tag::Err.build(self.effects.catalog.constructor(failure, arg));
        let [just, nil] = self.lib.option_tags().ok_or_else(|| unsupported(site))?;
        let (present, absent) = match op {
            SystemOp::Http => (Tag::Ok(None).build(self.http_response()), None),
            SystemOp::Environment => {
                let present = Tag::Enum(just).build(self.fresh_port(text).data(Some(text)));
                let absent = Data::Symbol(Tag::Enum(nil), None);
                (
                    Tag::Ok(None).build(present),
                    Some(Tag::Ok(None).build(absent)),
                )
            }
            SystemOp::Process => {
                let int = Ty::Scalar(Base::Int);
                let code = self.fresh_port(int).data(Some(int));
                let present = Tag::Enum(just).build(code);
                let absent = Data::Symbol(Tag::Enum(nil), None);
                let bytes = Ty::Bytes(self.attached.layouts[text::BYTES].id);
                let mut success = |code: Data| {
                    let fields = Fields::from([
                        ("code".to_owned(), code),
                        (
                            "stderr".to_owned(),
                            self.fresh_port(bytes).data(Some(bytes)),
                        ),
                        (
                            "stdout".to_owned(),
                            self.fresh_port(bytes).data(Some(bytes)),
                        ),
                    ]);
                    Tag::Ok(None).build(Data::Record(Some(OUTPUT.to_owned()), Rc::new(fields)))
                };
                (success(present), Some(success(absent)))
            }
        };
        let (layout, tags) = if let Some(absent) = absent {
            let (layout, [success, absent, failure]) =
                self.reply_layout([present, absent, err], site)?;
            (
                layout,
                SystemTags {
                    success,
                    absent: Some(absent),
                    failure,
                },
            )
        } else {
            let (layout, [success, failure]) = self.reply_layout([present, err], site)?;
            (
                layout,
                SystemTags {
                    success,
                    absent: None,
                    failure,
                },
            )
        };
        self.effects
            .catalog
            .hosts
            .insert(id, HostOp::System(op, tags));
        self.effects
            .catalog
            .hosts
            .insert(failure, HostOp::SystemRaise(op));
        self.effects.system.insert(op, Replies { failure, layout });
        Ok(())
    }

    pub(super) fn system_reply(&mut self, op: SystemOp) -> Port {
        let i = self.opaque(Kind::Closure);
        let layout = &self.effects.system[&op].layout;
        self.effects.closures.insert(i, layout.cases.clone());
        Port::Variant(i)
    }

    fn http_response(&mut self) -> Data {
        let bytes = Ty::Bytes(self.attached.layouts[text::BYTES].id);
        let int = Ty::Scalar(Base::Int);
        let headers = lists::Columns {
            shape: Self::header_shape(),
            slots: [Base::Str, Base::Int, Base::Int]
                .map(|b| self.fresh_port(Ty::List(b)).slot().unwrap())
                .into(),
        };
        let fields = Fields::from([
            ("body".into(), self.fresh_port(bytes).data(Some(bytes))),
            ("headers".into(), Data::Columns(headers)),
            ("status".into(), self.fresh_port(int).data(Some(int))),
        ]);
        Data::Record(Some(RESPONSE.to_owned()), Rc::new(fields))
    }

    fn http_fields(&mut self, output: &Data, site: &Node) -> Check<Port> {
        let Data::Record(Some(name), fields) = output else {
            return Err(mismatch(site));
        };
        if name != RESPONSE {
            return Err(mismatch(site));
        }
        let field = |name: &str| fields.get(name).cloned().ok_or_else(|| mismatch(site));
        let bytes = Ty::Bytes(self.attached.layouts[text::BYTES].id);
        let body = self.typed_port(field("body")?, bytes, site)?;
        let headers = self.http_headers(field("headers")?, site)?;
        let status = self.typed_port(field("status")?, Ty::Scalar(Base::Int), site)?;
        let mut parts = vec![body];
        parts.extend(headers.iter().copied().map(Port::Sequence));
        parts.push(status);
        self.system_packet(SystemOp::Http, 0, parts, site)
    }

    fn process_fields(&mut self, output: &Data, code: Data, site: &Node) -> Check<Port> {
        let Data::Record(Some(name), fields) = output else {
            return Err(mismatch(site));
        };
        if name != OUTPUT {
            return Err(mismatch(site));
        }
        if let Data::Variant(i, origin) = code {
            let result = self.dispatch_variant(i, origin, site, |d, v| {
                Ok(d.process_fields(output, v, site)?.data(None))
            })?;
            return self.port(result, site);
        }
        let [just, nil] = self.lib.option_tags().ok_or_else(|| unsupported(site))?;
        let mut parts = Vec::new();
        let index = match code {
            Data::Symbol(Tag::Enum(k), Some(n)) if k == just => {
                parts.push(self.typed_port((*n).clone(), Ty::Scalar(Base::Int), site)?);
                0
            }
            Data::Symbol(Tag::Enum(k), None) if k == nil => 1,
            _ => return Err(mismatch(site)),
        };
        let bytes = Ty::Bytes(self.attached.layouts[text::BYTES].id);
        for name in ["stderr", "stdout"] {
            let value = fields.get(name).ok_or_else(|| mismatch(site))?;
            parts.push(self.typed_port(value.clone(), bytes, site)?);
        }
        self.system_packet(SystemOp::Process, index, parts, site)
    }

    fn optional_text(&mut self, op: SystemOp, value: &Data, site: &Node) -> Check<Port> {
        if let Data::Variant(i, origin) = value {
            let out = self.dispatch_variant(*i, origin.clone(), site, |d, v| {
                Ok(d.optional_text(op, &v, site)?.data(None))
            })?;
            return self.port(out, site);
        }
        let [just, nil] = self.lib.option_tags().ok_or_else(|| unsupported(site))?;
        match value {
            Data::Symbol(Tag::Enum(k), Some(v)) if *k == just => {
                let text = self.typed_port((**v).clone(), Ty::Scalar(Base::Str), site)?;
                self.system_packet(op, 0, vec![text], site)
            }
            Data::Symbol(Tag::Enum(k), None) if *k == nil => {
                self.system_packet(op, 1, vec![], site)
            }
            _ => Err(mismatch(site)),
        }
    }

    pub(super) fn system_answer(&mut self, op: SystemOp, value: Data, site: &Node) -> Check<Port> {
        match value {
            Data::Variant(i, origin) => {
                let result = self.dispatch_variant(i, origin, site, |d, v| {
                    Ok(d.system_answer(op, v, site)?.data(None))
                })?;
                self.port(result, site)
            }
            Data::Symbol(Tag::Ok(_), Some(value)) => match op {
                SystemOp::Http => self.http_fields(&value, site),
                SystemOp::Environment => self.optional_text(op, &value, site),
                SystemOp::Process => {
                    let Data::Record(_, fields) = value.as_ref() else {
                        return Err(mismatch(site));
                    };
                    let code = fields.get("code").ok_or_else(|| mismatch(site))?.clone();
                    self.process_fields(&value, code, site)
                }
            },
            Data::Symbol(Tag::Err, Some(error)) => {
                let Data::Symbol(Tag::Error(id), Some(arg)) = error.as_ref() else {
                    return Err(mismatch(site));
                };
                if *id != self.effects.system[&op].failure {
                    return Err(mismatch(site));
                }
                let text = self.typed_port((**arg).clone(), Ty::Scalar(Base::Str), site)?;
                let last = self.effects.system[&op].layout.cases.len() - 1;
                self.system_packet(op, last, vec![text], site)
            }
            _ => Err(mismatch(site)),
        }
    }

    fn system_packet(
        &mut self,
        op: SystemOp,
        index: usize,
        parts: Vec<Port>,
        site: &Node,
    ) -> Check<Port> {
        let layout = &self.effects.system[&op].layout;
        let tag = layout.cases[index].tag;
        let targets = &layout.fields[index];
        if targets.len() != parts.len() {
            return Err(mismatch(site));
        }
        for (&target, from) in targets.iter().zip(parts) {
            let Source::Cell(to) = target else {
                return Err(mismatch(site));
            };
            self.steps.push(Step::Set {
                to,
                from: from.slot().ok_or_else(|| mismatch(site))?,
            });
        }
        let port = self.system_reply(op);
        self.emit_control(Control::Closing(Closing::Make {
            tag,
            to: port.slot().unwrap(),
        }));
        Ok(port)
    }
}
