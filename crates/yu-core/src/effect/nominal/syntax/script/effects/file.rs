//! Each file operation has one declared result. A mock resumption and
//! a terminal provider must produce exactly the same immutable variants.
use super::*;
use crate::recursive::branch::handlers::{Closing, IO_ERRORS, Source};

use super::super::text::{BYTES, PATH};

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
    let item = one(&ok, K::TypeExpression)?;
    if let Ok(pair) = one(&item, K::ParenthesizedTypeGroup) {
        let [left, right] = children(&pair, [K::TypeExpression, K::TypeExpression])?;
        if identifier(&left)? == "str"
            && left.first_child().is_none()
            && right.first_child().is_none()
        {
            return match identifier(&right)?.as_str() {
                "range" => Ok(FileOp::ReadAt),
                "int" => Ok(FileOp::ReadChunk),
                _ => Err(unsupported(ty)),
            };
        }
        return Err(unsupported(ty));
    }
    match arg(&ok)?.as_str() {
        "str" => Ok(FileOp::Load),
        "unit" => Ok(FileOp::Store),
        _ => Err(unsupported(ty)),
    }
}

pub(in super::super) fn path(i: usize) -> Data {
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
    metadata: Option<Rc<Metadata>>,
    layouts: HashMap<FileOp, Layout>,
}

struct Layout {
    alternatives: Rc<[escape::Alternative]>,
    inputs: Vec<Vec<Source>>,
}

impl Driver<'_> {
    // Freeze the range in the same order as escape::relocate. A missing
    // endpoint never limits traversal, even after a multi-shot resumption.
    pub(super) fn range_template(&mut self) -> Data {
        let mut port = |b| Expr::Read(1 + self.transfer_cell(Expr::Literal(Self::filler(b))));
        Data::Range(Rc::new(flow::Range {
            checked_start: None,
            edges: None,
            start: port(Base::Int),
            bounded: Some(port(Base::Bool)),
            end: Some(port(Base::Int)),
        }))
    }

    fn range_fields(&mut self, r: flow::Range) -> [Expr; 3] {
        r.fields().map(|expr| self.push(expr, Event::Private))
    }

    pub(super) fn range_packet(&mut self, r: flow::Range) -> Data {
        let edges = r.edges;
        let [start, flag, end] = self.range_fields(r);
        Data::Range(Rc::new(flow::Range {
            edges,
            // The VM packet has three fields, matching range_template.
            checked_start: None,
            start,
            bounded: Some(flag),
            end: Some(end),
        }))
    }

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
        let meta = id("std::io::file::file", "meta")?;
        let load = id("std::io::file::file", "load")?;
        let store = id("std::io::file::file", "store")?;
        let touch = id("std::io::file::file", "ambient_touch")?;
        let get = id("std::io::file::file", "ambient_get")?;
        let set = id("std::io::file::file", "ambient_set")?;
        let read = id("std::io::file::file", "read_at")?;
        let chunk = id("std::io::file::file", "read_chunk")?;
        let write = id("std::io::file::file", "write_at")?;
        let errors = IO_ERRORS
            .iter()
            .map(|name| id("std::io::file::io_err", name))
            .collect::<Check<Vec<_>>>()?;
        let path_ty = self.effects.catalog.ops[load].input;
        if !matches!(path_ty, Ty::Path(_))
            || !self.effects.catalog.signature(chunk).path_chunk(path_ty)
            || !self.effects.catalog.signature(store).path_text(path_ty)
            || !self.effects.catalog.signature(set).path_text(path_ty)
            || !self
                .effects
                .catalog
                .signature(read)
                .path_range(path_ty, false)
            || !self
                .effects
                .catalog
                .signature(write)
                .path_range(path_ty, true)
            || self.effects.catalog.ops[write].output != Ty::IoResult(FileOp::Store)
            || self.effects.catalog.ops[set].output != Ty::Unit
            || self.effects.catalog.ops[get].input != path_ty
            || self.effects.catalog.ops[get].output != Ty::Scalar(Base::Str)
            || self.effects.catalog.ops[touch].input != path_ty
            || self.effects.catalog.ops[touch].output != Ty::IoResult(FileOp::Store)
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
                .hosts
                .insert(error, HostOp::Raise(IO_ERRORS[i]));
        }
        for (operation, op) in [
            (load, FileOp::Load),
            (store, FileOp::Store),
            (read, FileOp::ReadAt),
            (chunk, FileOp::ReadChunk),
        ] {
            if self.effects.catalog.ops[operation].output != Ty::IoResult(op) {
                return Err(unsupported(site));
            }
            let mut alternatives = Vec::new();
            let mut inputs = Vec::new();
            let mut tags = [0; 5];
            for (idx, tag) in tags.iter_mut().enumerate() {
                let text = Ty::Scalar(Base::Str);
                let mut body = if idx == 0 && matches!(op, FileOp::ReadAt | FileOp::ReadChunk) {
                    let contents = self.fresh_port(text).data(Some(text));
                    let position = if op == FileOp::ReadAt {
                        self.range_template()
                    } else {
                        let int = Ty::Scalar(Base::Int);
                        self.fresh_port(int).data(Some(int))
                    };
                    Tag::Ok(None).build(Data::Tuple(vec![contents, position].into()))
                } else if idx == 0 {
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
                .hosts
                .insert(operation, HostOp::File(op, Some(tags)));
            // Store and touch both reply with result unit io_err. They
            // share the same VM layouts, including in a mock's resumption.
            if op == FileOp::Store {
                self.effects
                    .catalog
                    .hosts
                    .insert(write, HostOp::File(FileOp::WriteAt, Some(tags)));
                self.effects
                    .catalog
                    .hosts
                    .insert(touch, HostOp::File(FileOp::AmbientTouch, Some(tags)));
            }
        }
        self.effects
            .catalog
            .hosts
            .insert(get, HostOp::File(FileOp::AmbientGet, None));
        self.effects
            .catalog
            .hosts
            .insert(set, HostOp::File(FileOp::AmbientSet, None));
        self.prepare_metadata(meta, path_ty, site)?;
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
            Data::Symbol(Tag::Ok(_), Some(v))
                if matches!(op, FileOp::ReadAt | FileOp::ReadChunk) =>
            {
                let Data::Tuple(pair) = v.as_ref() else {
                    return Err(mismatch(site));
                };
                let [s, position] = pair.as_ref() else {
                    return Err(mismatch(site));
                };
                fields.push(
                    self.typed_port(s.clone(), text, site)?
                        .slot()
                        .ok_or_else(|| mismatch(site))?,
                );
                if op == FileOp::ReadAt {
                    let Data::Range(r) = position else {
                        return Err(mismatch(site));
                    };
                    for field in self.range_fields((**r).clone()) {
                        fields.push(self.slot(field));
                    }
                } else {
                    fields.push(
                        self.typed_port(position.clone(), Ty::Scalar(Base::Int), site)?
                            .slot()
                            .ok_or_else(|| mismatch(site))?,
                    );
                }
                0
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

use crate::recursive::branch::handlers::{FileKind, MetaTags};

struct Metadata {
    record: Rc<[escape::Alternative]>,
    kinds: Rc<[escape::Alternative]>,
    modified: Rc<[escape::Alternative]>,
    fields: [usize; 4],
    nanos: usize,
}

const META: &str = "std::io::file::file_meta";
const INSTANT: &str = "std::time::instant";

impl Driver<'_> {
    pub(super) fn recipe(&mut self, mut body: Data, site: &Node) -> Check<escape::Alternative> {
        let layout = Self::capture_layout(&mut body, site)?;
        let tag = self.steps.len();
        self.emit_control(Control::Closing(Closing::Recipe { layout }));
        Ok(escape::Alternative {
            tag,
            other: Vec::new(),
            body,
        })
    }

    fn prepare_metadata(&mut self, meta: usize, path: Ty, site: &Node) -> Check<()> {
        let sig = &self.effects.catalog.ops[meta];
        if sig.input != path
            || !self
                .attached
                .layouts
                .get(META)
                .is_some_and(|l| sig.output == Ty::Metadata(l.id))
        {
            return Err(unsupported(site));
        }
        let kind = self
            .types
            .owner("std::io::file::file_kind")
            .ok_or_else(|| unsupported(site))?;
        let opt = self
            .lib
            .exports
            .owner("opt")
            .ok_or_else(|| unsupported(site))?;
        let mut variants = Vec::new();
        let mut tags = MetaTags {
            record: 0,
            kinds: [0; 6],
            modified: [0; 2],
        };
        for (category, name) in FileKind::ALL {
            let key = self
                .types
                .constructor(kind, name)
                .ok_or_else(|| unsupported(site))?;
            let case = self.recipe(Data::Symbol(Tag::Enum(key), None), site)?;
            tags.kinds[category as usize] = case.tag;
            variants.push(case);
        }
        let kinds: Rc<[_]> = variants.into();
        let nanos = self.fresh_port(Ty::Scalar(Base::Int));
        let instant = Data::Record(
            Some(INSTANT.into()),
            Rc::new(Fields::from([("epoch_nanos".into(), nanos.data(None))])),
        );
        let nil = self
            .types
            .constructor(opt, "nil")
            .ok_or_else(|| unsupported(site))?;
        let just = self
            .types
            .constructor(opt, "just")
            .ok_or_else(|| unsupported(site))?;
        let none = self.recipe(Data::Symbol(Tag::Enum(nil), None), site)?;
        let some = self.recipe(Tag::Enum(just).build(instant), site)?;
        tags.modified = [none.tag, some.tag];
        let modified: Rc<[_]> = Rc::from([none, some]);
        let k = self.opaque(Kind::Closure);
        let m = self.opaque(Kind::Closure);
        self.effects.closures.insert(k, kinds.clone());
        self.effects.closures.insert(m, modified.clone());
        let ro = self.fresh_port(Ty::Scalar(Base::Bool));
        let size = self.fresh_port(Ty::Scalar(Base::Int));
        let fields = Fields::from([
            ("kind".into(), Data::Variant(k, None)),
            ("modified".into(), Data::Variant(m, None)),
            ("readonly".into(), ro.data(None)),
            ("size".into(), size.data(None)),
        ]);
        let record = self.recipe(Data::Record(Some(META.into()), Rc::new(fields)), site)?;
        tags.record = record.tag;
        self.effects.file.metadata = Some(Rc::new(Metadata {
            record: Rc::from([record]),
            kinds,
            modified,
            fields: [k, m, ro.slot().unwrap(), size.slot().unwrap()],
            nanos: nanos.slot().unwrap(),
        }));
        self.effects
            .catalog
            .hosts
            .insert(meta, HostOp::Metadata(tags));
        Ok(())
    }

    pub(super) fn metadata_reply(&mut self) -> Port {
        let slot = self.opaque(Kind::Closure);
        let metadata = self.effects.file.metadata.as_ref().unwrap();
        self.effects.closures.insert(slot, metadata.record.clone());
        Port::Product(slot)
    }

    fn metadata_variant(
        &mut self,
        v: Data,
        cases: &[escape::Alternative],
        target: usize,
        nanos: usize,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Variant(i, origin) = v {
            return self.dispatch_variant(i, origin, site, |d, v| {
                d.metadata_variant(v, cases, target, nanos, site)
            });
        }
        let Data::Symbol(tag, inner) = v else {
            return Err(mismatch(site));
        };
        let case = cases
            .iter()
            .find(
                |a| matches!(&a.body,Data::Symbol(t,x) if *t==tag && x.is_some()==inner.is_some()),
            )
            .ok_or_else(|| mismatch(site))?;
        if let Some(x) = inner {
            let Data::Record(Some(owner), fields) = x.as_ref() else {
                return Err(mismatch(site));
            };
            if owner != INSTANT {
                return Err(mismatch(site));
            }
            let n = self.typed_port(fields["epoch_nanos"].clone(), Ty::Scalar(Base::Int), site)?;
            self.steps.push(Step::Set {
                to: nanos,
                from: n.slot().ok_or_else(|| mismatch(site))?,
            });
        }
        self.emit_control(Control::Closing(Closing::Make {
            tag: case.tag,
            to: target,
        }));
        Ok(Data::unit())
    }

    pub(super) fn metadata_answer(&mut self, value: Data, site: &Node) -> Check<Port> {
        let Data::Record(Some(owner), fields) = value else {
            return Err(mismatch(site));
        };
        if owner != META {
            return Err(mismatch(site));
        }
        let meta = self
            .effects
            .file
            .metadata
            .clone()
            .ok_or_else(|| unsupported(site))?;
        let [kind, modified, ro, size] = meta.fields;
        self.metadata_variant(fields["kind"].clone(), &meta.kinds, kind, meta.nanos, site)?;
        self.metadata_variant(
            fields["modified"].clone(),
            &meta.modified,
            modified,
            meta.nanos,
            site,
        )?;
        for (key, to, base) in [("readonly", ro, Base::Bool), ("size", size, Base::Int)] {
            let x = self.typed_port(fields[key].clone(), Ty::Scalar(base), site)?;
            self.steps.push(Step::Set {
                to,
                from: x.slot().ok_or_else(|| mismatch(site))?,
            });
        }
        let result = self.metadata_reply();
        self.emit_control(Control::Closing(Closing::Make {
            tag: meta.record[0].tag,
            to: result.slot().unwrap(),
        }));
        Ok(result)
    }
}
