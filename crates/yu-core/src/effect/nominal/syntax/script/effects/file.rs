//! Each file operation has one declared result. A mock resumption and
//! a terminal provider must produce exactly the same immutable variants.
use super::*;
use crate::recursive::branch::handlers::{Closing, IO_ERRORS, Source};

const PATH: &str = "std::text::path::path";
const BYTES: &str = "std::text::bytes::bytes";

pub(super) fn signature(ty: &Node) -> Check<FileOp> {
    let [ok, err] = children(ty, [K::TypeApplyArgument, K::TypeApplyArgument])?;
    let arg = |node: &Node| {
        let name = one(node, K::TypeExpression)?;
        if name.first_child().is_some() {
            return Err(unsupported(node));
        }
        identifier(&name)
    };
    if identifier(ty)? != "result" || arg(&err)? != "io_err" {
        return Err(unsupported(ty));
    }
    match arg(&ok)?.as_str() {
        "str" => Ok(FileOp::Load),
        "unit" => Ok(FileOp::Store),
        _ => Err(unsupported(ty)),
    }
}

pub(super) fn path(i: usize) -> Data {
    let record = |owner: &str, key: &str, item| {
        Data::Record(
            Some(owner.into()),
            Rc::new(Fields::from([(key.into(), item)])),
        )
    };
    record(PATH, "raw", record(BYTES, "data", Data::Sequence(i)))
}

#[derive(Default)]
pub(super) struct Replies {
    errors: Vec<usize>,
    layouts: HashMap<FileOp, Layout>,
}

struct Layout {
    alternatives: Rc<[escape::Alternative]>,
    inputs: Vec<Vec<Source>>,
}

impl Driver<'_> {
    pub(super) fn path_input(&mut self, value: Data, site: &Node) -> Check<Port> {
        let Data::Record(Some(name), p) = value else {
            return Err(mismatch(site));
        };
        let Some(Data::Record(Some(inner), bytes)) = p.get("raw") else {
            return Err(mismatch(site));
        };
        if name != PATH || inner != BYTES {
            return Err(mismatch(site));
        }
        let list = bytes.get("data").ok_or_else(|| mismatch(site))?;
        self.typed_port(list.clone(), Ty::List(Base::Int), site)
    }

    pub(in super::super) fn prepare_file(&mut self, site: &Node) -> Check<()> {
        let id = |family, label| {
            self.effects
                .catalog
                .operation(family, label, site)?
                .ok_or_else(|| unsupported(site))
        };
        let load = id("std::io::file::file", "load")?;
        let store = id("std::io::file::file", "store")?;
        let errors = IO_ERRORS
            .iter()
            .map(|name| id("std::io::file::io_err", name))
            .collect::<Check<Vec<_>>>()?;
        let path_ty = self.effects.catalog.ops[load].input;
        if !matches!(path_ty, Ty::Path(_))
            || !self.effects.catalog.signature(store).path_text(path_ty)
        {
            return Err(unsupported(site));
        }
        for (i, &error) in errors.iter().enumerate() {
            let sig = &self.effects.catalog.ops[error];
            if !(if i == 3 {
                sig.payload.path_text(path_ty)
            } else {
                sig.input == path_ty
            }) {
                return Err(unsupported(site));
            }
            self.effects
                .catalog
                .files
                .insert(error, HostOp::Raise(IO_ERRORS[i]));
        }
        for (operation, op) in [(load, FileOp::Load), (store, FileOp::Store)] {
            if self.effects.catalog.ops[operation].output != Ty::IoResult(op) {
                return Err(unsupported(site));
            }
            let mut alternatives = Vec::new();
            let mut inputs = Vec::new();
            let mut tags = [0; 5];
            for (idx, tag) in tags.iter_mut().enumerate() {
                let text = Ty::Scalar(Base::Str);
                let mut body = if idx == 0 {
                    let ty = if op == FileOp::Load { text } else { Ty::Unit };
                    Tag::Ok(None).build(self.fresh_port(ty).data(Some(ty)))
                } else {
                    let mut value = self.fresh_port(path_ty).data(Some(path_ty));
                    if idx == 4 {
                        value =
                            Data::Tuple(vec![value, self.fresh_port(text).data(Some(text))].into());
                    }
                    Tag::Err.build(Tag::Error(errors[idx - 1]).build(value))
                };
                let layout = Self::capture_layout(&mut body, site)?;
                *tag = self.steps.len();
                inputs.push(layout.clone());
                self.emit_control(Control::Closing(Closing::Recipe { layout }));
                alternatives.push(escape::Alternative {
                    tag: *tag,
                    other: Vec::new(),
                    body,
                });
            }
            self.effects.file.layouts.insert(
                op,
                Layout {
                    alternatives: alternatives.into(),
                    inputs,
                },
            );
            self.effects
                .catalog
                .files
                .insert(operation, HostOp::File(op, tags));
        }
        self.effects.file.errors = errors;
        Ok(())
    }

    pub(super) fn file_reply(&mut self, op: FileOp) -> Port {
        let slot = self.opaque(Kind::Closure);
        self.effects
            .closures
            .insert(slot, self.effects.file.layouts[&op].alternatives.clone());
        Port::Variant(slot)
    }

    pub(super) fn file_answer(&mut self, op: FileOp, value: Data, site: &Node) -> Check<Port> {
        let text = Ty::Scalar(Base::Str);
        let mut fields = Vec::new();
        let index = match value {
            Data::Variant(i, origin) => {
                let data = self.dispatch_variant(i, origin, site, |d, v| {
                    Ok(d.file_answer(op, v, site)?.data(None))
                })?;
                return self.port(data, site);
            }
            Data::Symbol(Tag::Ok(_), Some(v)) => {
                let ty = if op == FileOp::Load { text } else { Ty::Unit };
                if let Some(i) = self.typed_port((*v).clone(), ty, site)?.slot() {
                    fields.push(i)
                }
                0
            }
            Data::Symbol(Tag::Err, Some(v)) => {
                let Data::Symbol(Tag::Error(id), Some(arg)) = &*v else {
                    return Err(mismatch(site));
                };
                let i = self
                    .effects
                    .file
                    .errors
                    .iter()
                    .position(|k| k == id)
                    .ok_or_else(|| mismatch(site))?;
                let path = if i == 3 {
                    let Data::Tuple(pair) = &**arg else {
                        return Err(mismatch(site));
                    };
                    let [path, msg] = pair.as_ref() else {
                        return Err(mismatch(site));
                    };
                    fields.push(
                        self.typed_port(msg.clone(), text, site)?
                            .slot()
                            .ok_or_else(|| mismatch(site))?,
                    );
                    path
                } else {
                    arg.as_ref()
                };
                fields.insert(
                    0,
                    self.path_input(path.clone(), site)?
                        .slot()
                        .ok_or_else(|| mismatch(site))?,
                );
                1 + i
            }
            _ => return Err(mismatch(site)),
        };
        // No effect or user call can intervene between writing the
        // recipe inputs and freezing the copy for this shot.
        let layout = &self.effects.file.layouts[&op];
        let tag = layout.alternatives[index].tag;
        let inputs = &layout.inputs[index];
        if inputs.len() != fields.len() {
            return Err(mismatch(site));
        }
        for (&target, from) in inputs.iter().zip(fields) {
            let Source::Cell(to) = target else {
                return Err(mismatch(site));
            };
            self.steps.push(Step::Set { to, from });
        }
        let port = self.file_reply(op);
        self.emit_control(Control::Closing(Closing::Make {
            tag,
            to: port.slot().unwrap(),
        }));
        Ok(port)
    }
}
