//! Translate values at the host boundary only. User handlers receive
//! the original typed values, including opaque paths and open ranges.
use super::*;
use crate::recursive::branch::handlers::file_error;

// Use the same constructor handles as ordinary source patterns. The
// script VM's local layout and closure indices do not leave its image.
pub(in super::super) struct Answers {
    pub ok: Arc<Tag>,
    pub err: Arc<Tag>,
    pub errors: [Arc<Tag>; 4],
}

pub(in super::super) struct Metadata {
    pub layout: Arc<Structure>,
    pub instant: Arc<Structure>,
    pub kinds: [Arc<Tag>; 6],
    pub nil: Arc<Tag>,
    pub just: Arc<Tag>,
}

fn path_bytes(path: &V) -> Run<Vec<Value>> {
    let bytes = path.path_data()?;
    (0..bytes.len()?).map(|i| bytes.at(i)?.scalar()).collect()
}

fn instance(layout: &Arc<Structure>, fields: Vec<V>) -> V {
    V::Struct(
        Rc::new(Instance {
            layout: layout.clone(),
            fields,
        }),
        false,
    )
}

impl Invocation<'_> {
    pub(super) fn provide(
        &mut self,
        request: RequestKind<'_>,
        site: Option<&host::Location>,
    ) -> Run<Response> {
        let files = self.files.get_or_insert_with(Default::default);
        let result = self.host.serve_file(request, site, files);
        self.checked(result)
    }

    pub(super) fn metadata(
        &mut self,
        meta: &Metadata,
        site: Option<&host::Location>,
        path: V,
    ) -> Run<V> {
        let bytes = path_bytes(&path)?;
        let Response::Metadata {
            kind,
            size,
            readonly,
            modified,
        } = self.provide(RequestKind::Metadata(&bytes), site)?
        else {
            return Err(Invalid);
        };
        let time = match modified {
            Some(ns) => V::tagged(
                meta.just.clone(),
                Some(instance(&meta.instant, vec![V::pack(Value::Num(ns))])),
            ),
            None => V::tagged(meta.nil.clone(), None),
        };
        Ok(instance(
            &meta.layout,
            vec![
                V::tagged(meta.kinds[kind as usize].clone(), None),
                V::pack(Value::Num(size.into())),
                V::Bit(readonly),
                time,
            ],
        ))
    }

    pub(super) fn file(
        &mut self,
        op: FileOp,
        tags: &Answers,
        site: Option<&host::Location>,
        value: V,
    ) -> Run<V> {
        use FileOp::*;
        let fields = match &value {
            V::Tuple(items, _) => items.as_slice(),
            _ => std::slice::from_ref(&value),
        };
        let mut position = None;
        let mut span = None;
        let (path, text) = match (op, fields) {
            (Load | AmbientGet | AmbientTouch, [p]) => (p, None),
            (Store | AmbientSet, [p, s]) => (p, Some(s.text()?)),
            (ReadAt, [p, range @ V::Range(_)]) => {
                span = Some(range);
                (p, None)
            }
            (WriteAt, [p, V::Range(_), s]) => (p, Some(s.text()?)),
            (ReadChunk, [p, start, size]) => {
                position = Some((start.integer()?, size.integer()?));
                (p, None)
            }
            _ => return Err(Invalid),
        };
        let bytes = path_bytes(path)?;
        let request = match &position {
            Some((start, size)) => RequestKind::ReadChunk {
                path: &bytes,
                start,
                size,
            },
            None => RequestKind::File {
                op,
                path: &bytes,
                text,
            },
        };
        let Response::File(result) = self.provide(request, site)? else {
            return Err(Invalid);
        };
        let success = match result {
            Ok(Some(s)) if op == ReadChunk => {
                let next = position.ok_or(Invalid)?.0 + s.len();
                V::tuple(vec![V::pack(Value::Text(s)), V::pack(Value::Num(next))])
            }
            Ok(Some(s)) if op == ReadAt => {
                V::tuple(vec![V::pack(Value::Text(s)), span.ok_or(Invalid)?.clone()])
            }
            Ok(Some(s)) if op == Load => V::pack(Value::Text(s)),
            Ok(None) if matches!(op, Store | WriteAt | AmbientTouch) => V::Unit,
            Ok(Some(s)) if op == AmbientGet => return Ok(V::pack(Value::Text(s))),
            Ok(None) if op == AmbientSet => return Ok(V::Unit),
            Ok(_) => return Err(Invalid),
            Err(error) => {
                let (i, detail) = file_error(error);
                let payload = match detail {
                    Some(message) => V::tuple(vec![path.clone(), V::pack(Value::Text(message))]),
                    None => path.clone(),
                };
                let failure = V::tagged(tags.errors[i].clone(), Some(payload));
                return Ok(V::tagged(tags.err.clone(), Some(failure)));
            }
        };
        Ok(V::tagged(tags.ok.clone(), Some(success)))
    }
}
