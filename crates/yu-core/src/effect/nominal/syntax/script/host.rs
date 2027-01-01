//! Terminal interpreters for bundled host acts. An unsupported host
//! still runs pure code, user handlers and their continuations.
use super::*;
use crate::recursive::branch::handlers::{ArgSource, RequestKind, Response};
use num_bigint::BigInt;

#[cfg(not(target_arch = "wasm32"))]
mod chunk;
#[cfg(not(target_family = "wasm"))]
mod float_rows;
#[cfg(all(feature = "hdf5-system", not(target_family = "wasm")))]
mod hdf5;
#[cfg(all(feature = "read-streams", not(target_family = "wasm")))]
mod read_stream;
#[cfg(not(target_family = "wasm"))]
mod system;
#[cfg(not(target_family = "wasm"))]
mod tcp;
#[cfg(not(target_arch = "wasm32"))]
mod text;
#[cfg(not(target_family = "wasm"))]
mod window;
#[cfg(not(target_family = "wasm"))]
pub use window::with_window_host;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Host {
    #[default]
    Native,
    /// In-memory preview. Supply arguments and collect output, without ambient I/O.
    Preview,
    Unsupported,
    MockServer,
}

impl Host {
    pub(super) fn write(self, out: &mut impl io::Write, text: &str) -> Result<(), RunError> {
        match self {
            Host::Native | Host::Preview | Host::MockServer => {
                out.write_all(text.as_bytes()).map_err(RunError::Io)
            }
            Host::Unsupported => Err(unavailable("std::io::console::out", None)),
        }
    }

    pub(super) fn serve(
        self,
        request: RequestKind<'_>,
        site: Option<&Location>,
        files: &mut Files,
        server: &mut Server,
        resource: &mut impl FnMut(&str) -> Result<Arc<str>, String>,
        shape: impl FnOnce(
            crate::recursive::branch::handlers::ShapeOp,
            &str,
        ) -> Result<Arc<str>, RunError>,
        args: impl FnOnce(ArgSource) -> Arguments,
    ) -> Result<Response, RunError> {
        match request {
            RequestKind::SystemRaise(op, message) => Err(RunError::Abort(
                format!("unhandled {}::failed: {message}", op.error()).into(),
            )),
            RequestKind::System(req) => {
                #[cfg(not(target_family = "wasm"))]
                if self == Host::Native {
                    return Ok(Response::System(
                        system::serve(req).map_err(|e| e.to_string().into()),
                    ));
                }
                let name = match req {
                    crate::recursive::branch::handlers::SystemRequest::Process(..) => {
                        "std::io::process"
                    }
                    crate::recursive::branch::handlers::SystemRequest::Http { .. } => {
                        "std::io::http"
                    }
                    crate::recursive::branch::handlers::SystemRequest::Environment(..) => {
                        "std::io::env"
                    }
                };
                Err(unavailable(name, site))
            }
            RequestKind::NetRaise(label) => Err(RunError::Abort(
                format!("unhandled std::io::net::net_err::{label}").into(),
            )),
            RequestKind::Listen(port) if self == Host::MockServer => {
                server.ports.push(port.clone());
                Ok(Response::Listen(server.ports.len().into()))
            }
            RequestKind::Port(listener) if self == Host::MockServer => {
                Ok(Response::Port(server.port(listener)?.clone()))
            }
            RequestKind::Accept(listener) if self == Host::MockServer => {
                server.port(listener)?;
                Ok(Response::Accept(server.accept()))
            }
            RequestKind::Respond { slot, payload } if self == Host::MockServer => {
                server.respond(slot, payload)
            }
            #[cfg(not(target_family = "wasm"))]
            RequestKind::Listen(port) if self == Host::Native => Ok(server.tcp.bind(port)),
            #[cfg(not(target_family = "wasm"))]
            RequestKind::Port(listener) if self == Host::Native => server.tcp.port(listener),
            #[cfg(not(target_family = "wasm"))]
            RequestKind::Accept(listener) if self == Host::Native => {
                server.tcp.accept(listener, None)
            }
            #[cfg(not(target_family = "wasm"))]
            RequestKind::NextConnection { listener, previous } if self == Host::Native => {
                server.tcp.accept(listener, Some(previous))
            }
            #[cfg(not(target_family = "wasm"))]
            RequestKind::Respond { slot, payload } if self == Host::Native => {
                server.tcp.respond(slot, payload)
            }
            RequestKind::Listen(_) | RequestKind::Port(_) => {
                Err(unavailable("std::io::net::net", site))
            }
            RequestKind::Accept(_)
            | RequestKind::Respond { .. }
            | RequestKind::NextConnection { .. } => Err(unavailable("std::io::net::server", site)),
            RequestKind::Shape(action, value) => shape(action, value).map(Response::Shape),
            RequestKind::Window(command) => {
                #[cfg(not(target_family = "wasm"))]
                if self == Host::Native {
                    return window::exchange(command, site)
                        .map(|reply| Response::Window(reply.into()));
                }
                #[cfg(target_family = "wasm")]
                let _ = command;
                Err(unavailable("std::window::host::surface", site))
            }
            RequestKind::Resource(path) => resource(path)
                .map(Response::Resource)
                .map_err(|message| RunError::Abort(message.into())),
            RequestKind::Arguments(source) => {
                self.allow_arguments(site)?;
                Ok(Response::Arguments(args(source)))
            }
            RequestKind::Clock => self.clock(site).map(Response::Clock),
            RequestKind::Rows(op) => {
                #[cfg(not(target_family = "wasm"))]
                if self == Host::Native {
                    return files.rows.serve(op).map(Response::Rows);
                }
                #[cfg(target_family = "wasm")]
                let _ = op;
                Err(unavailable("std::io::float_rows", site))
            }
            RequestKind::Hdf5(op) => {
                #[cfg(all(feature = "hdf5-system", not(target_family = "wasm")))]
                if self == Host::Native {
                    return files.hdf5.serve(op).map(Response::Hdf5);
                }
                #[cfg(not(all(feature = "hdf5-system", not(target_family = "wasm"))))]
                let _ = op;
                Err(unavailable("std::io::hdf5", site))
            }
            RequestKind::ReadStream(op) => {
                #[cfg(all(feature = "read-streams", not(target_family = "wasm")))]
                if self == Host::Native {
                    return files.streams.serve(op).map(Response::ReadStream);
                }
                #[cfg(not(all(feature = "read-streams", not(target_family = "wasm"))))]
                let _ = op;
                Err(unavailable("std::io::read_stream", site))
            }
            RequestKind::Metadata(_)
            | RequestKind::ReadChunk { .. }
            | RequestKind::File { .. }
            | RequestKind::Raise(_) => self.serve_file(request, site, files),
        }
    }

    pub(super) fn serve_file(
        self,
        request: RequestKind<'_>,
        site: Option<&Location>,
        files: &mut Files,
    ) -> Result<Response, RunError> {
        match request {
            RequestKind::Metadata(path) => {
                #[cfg(not(target_arch = "wasm32"))]
                if self == Host::Native {
                    return Ok(metadata(path));
                }
                #[cfg(target_arch = "wasm32")]
                let _ = path;
                Err(unavailable("std::io::file::file", site))
            }
            RequestKind::ReadChunk { path, start, size } => {
                #[cfg(not(target_arch = "wasm32"))]
                if self == Host::Native {
                    return Ok(Response::File(
                        native_path(path)
                            .and_then(|path| chunk::read(path, start, size))
                            .map(Some),
                    ));
                }
                #[cfg(target_arch = "wasm32")]
                let _ = (path, start, size);
                Err(unavailable("std::io::file::file", site))
            }
            RequestKind::File { op, path, text } => {
                #[cfg(not(target_arch = "wasm32"))]
                if self == Host::Native {
                    return files.serve(op, path, text);
                }
                #[cfg(target_arch = "wasm32")]
                let _ = (op, path, text, files);
                Err(unavailable("std::io::file::file", site))
            }
            RequestKind::Raise(label) => Err(RunError::Abort(
                format!("unhandled std::io::file::io_err::{label}").into(),
            )),
            _ => Err(RunError::InvalidImage),
        }
    }

    pub(super) fn allow_arguments(self, site: Option<&Location>) -> Result<(), RunError> {
        if self == Host::Unsupported {
            return Err(unavailable("std::io::args", site));
        }
        Ok(())
    }

    pub(super) fn clock(self, site: Option<&Location>) -> Result<BigInt, RunError> {
        #[cfg(not(target_arch = "wasm32"))]
        if self == Host::Native {
            return Ok(epoch_nanos(std::time::SystemTime::now()));
        }
        Err(unavailable("std::time::clock", site))
    }
}

// The host owns the session across all resumptions of an accept. In
// particular, restoring a branch must never restore a spent reply slot.
#[derive(Default)]
pub(super) struct Server {
    #[cfg(not(target_family = "wasm"))]
    tcp: tcp::Sockets,
    ports: Vec<BigInt>,
    responded: Vec<bool>,
}

impl Server {
    fn port(&self, handle: &BigInt) -> Result<&BigInt, RunError> {
        usize::try_from(handle)
            .ok()
            .and_then(|id| id.checked_sub(1))
            .and_then(|i| self.ports.get(i))
            .ok_or_else(|| RunError::Abort("invalid listener".into()))
    }

    fn accept(&mut self) -> Vec<(BigInt, Vec<u8>, BigInt)> {
        // Y2 RuntimeInProcessServerHost drains its two queued events once.
        if !self.responded.is_empty() {
            return vec![];
        }
        [b"first".as_slice(), b"second"]
            .into_iter()
            .map(|bytes| {
                self.responded.push(false);
                let slot = BigInt::from(self.responded.len());
                (slot.clone(), bytes.to_vec(), slot)
            })
            .collect()
    }

    fn respond(&mut self, slot: &BigInt, payload: &[Value]) -> Result<Response, RunError> {
        let used = usize::try_from(slot)
            .ok()
            .and_then(|id| id.checked_sub(1))
            .and_then(|i| self.responded.get_mut(i))
            .ok_or_else(|| RunError::Abort("invalid response slot".into()))?;
        if *used {
            return Ok(Response::NetError(4, None));
        }
        let bytes = byte_values(payload)?;
        *used = true;
        let text = String::from_utf8_lossy(&bytes);
        Ok(Response::Respond(Some(
            format!("mock-server respond {slot}: {text}\n").into(),
        )))
    }
}

fn byte_values(payload: &[Value]) -> Result<Vec<u8>, RunError> {
    payload
        .iter()
        .map(|v| match v {
            Value::Num(n) => u8::try_from(n).ok(),
            _ => None,
        })
        .collect::<Option<_>>()
        .ok_or_else(|| RunError::Abort("invalid response bytes".into()))
}

// Share the immutable source tree. Only a diagnostic renders the line.
#[derive(Clone)]
pub(super) enum Location {
    Syntax {
        tree: rowan::GreenNode,
        start: usize,
        name_end: usize,
        call_end: usize,
    },
    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    Printed(Box<Labels>),
}

// A checked print job only needs the two source excerpts, not a
// reconstructed syntax tree. Never memoize the result of the host call.
#[cfg(all(feature = "pdf", not(target_family = "wasm")))]
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(super) struct Labels {
    manuscript: bool,
    spans: (String, String),
}

impl Location {
    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    pub(super) fn labels(&self) -> Labels {
        Labels {
            manuscript: self.in_manuscript(),
            spans: self.render(),
        }
    }

    // Only the tail of the declaring file can move during rebinding.
    // A bundled library has no tail, regardless of the entry prefix length.
    pub(super) fn in_manuscript(&self) -> bool {
        match self {
            Self::Syntax { tree, call_end, .. } => {
                Node::new_root(tree.clone()).last_child().is_some_and(|n| {
                    n.kind() == K::Manuscript && *call_end > usize::from(n.text_range().start())
                })
            }
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            Self::Printed(labels) => labels.manuscript,
        }
    }

    pub(super) fn application(head: &Node) -> (Self, Option<Node>) {
        let mut tail = head.siblings(rowan::Direction::Next).skip(1).peekable();
        let mut end = head.text_range().end();
        while let Some(part) = tail.next_if(|n| n.kind() == K::PathTail) {
            end = part.text_range().end();
        }
        let call = tail.next_if(|n| {
            matches!(
                n.kind(),
                K::MlArgument | K::CallTail | K::ColonApplicationTail
            )
        });
        let location = Self::Syntax {
            tree: head.ancestors().last().unwrap().green().into_owned(),
            start: head.text_range().start().into(),
            name_end: end.into(),
            call_end: call.as_ref().map_or(end, |n| n.text_range().end()).into(),
        };
        (
            location,
            call.filter(|_| head.kind() == K::IdentifierExpression),
        )
    }

    fn render(&self) -> (String, String) {
        match self {
            Self::Syntax {
                tree,
                start,
                name_end,
                call_end,
            } => {
                let source = through_call_line(tree, *start);
                (
                    super::super::source_span(&source, *start, *name_end),
                    super::super::source_span(&source, *start, *call_end),
                )
            }
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            Self::Printed(labels) => labels.spans.clone(),
        }
    }
}

// Host diagnostics show the name and the application on the same first
// line. Keep its terminator (including CRLF) and the prefix for line
// numbers and insertion context, but never walk the rest of the module.
fn through_call_line(tree: &rowan::GreenNode, start: usize) -> String {
    use rowan::NodeOrToken;
    let mut source = String::with_capacity(start.saturating_add(128).min(tree.text_len().into()));
    let mut stack = vec![tree.children()];
    while let Some(children) = stack.last_mut() {
        match children.next() {
            Some(NodeOrToken::Node(node)) => stack.push(node.children()),
            Some(NodeOrToken::Token(token)) => {
                let chunk = token.text();
                let from = start.saturating_sub(source.len());
                if from < chunk.len()
                    && let Some(i) = chunk[from..].find('\n')
                {
                    source.push_str(&chunk[..from + i + 1]);
                    break;
                }
                source.push_str(chunk);
            }
            None => {
                stack.pop();
            }
        }
    }
    source
}

#[test]
fn host_excerpts_match_the_full_module_through_the_call_line() {
    for (src, needle, name) in [
        (
            "my α = 1\r\n\tmy λ = use_host(\r\n  α)\r\nsay 2",
            "use_host",
            "use_host",
        ),
        (
            "// 一\nmy a = long_name()\n\nmy b = 2",
            "long_name",
            "long_name",
        ),
        ("my a = read", "read", "read"),
        ("my a = 1\n\n", "\n\n", ""),
        ("my a = 1\n", "", ""),
    ] {
        let src: Arc<str> = src.into();
        let header = Arc::new(yu_syntax::scan_header(src.clone()));
        let parsed = yu_syntax::parse_file(src.clone(), header, Arc::default());
        let tree = parsed.green().clone();
        assert_eq!(tree.to_string(), src.as_ref());
        let start = src.rfind(needle).unwrap();
        let end = start + name.len();
        let limit = src[start..].find('\n').map_or(src.len(), |i| start + i + 1);
        assert_eq!(through_call_line(&tree, start), &src[..limit]);
        let site = Location::Syntax {
            tree,
            start,
            name_end: end,
            call_end: src.len(),
        };
        assert_eq!(
            site.render(),
            (
                super::super::source_span(&src, start, end),
                super::super::source_span(&src, start, src.len()),
            )
        );
    }
}

pub(super) fn unavailable(capability: &str, site: Option<&Location>) -> RunError {
    let mut message = format!(
        "runtime error [yulang.unsupported-host-capability]: host capability {capability} is not available in this runtime"
    );
    let spans = site.map(Location::render);
    if let Some((name, _)) = &spans {
        message.push_str(&format!("\n{name}"));
    }
    message.push_str("\nhint: use a host that grants this capability or handle the capability with a mock effect handler");
    if let Some((_, call)) = spans {
        message.push_str(&format!("\nnote: application occurs here\n{call}"));
    }
    RunError::Abort(message.into())
}

#[cfg(not(target_arch = "wasm32"))]
fn native_path(path: &[Value]) -> io::Result<std::path::PathBuf> {
    use std::path::PathBuf;
    let invalid = || io::Error::from(io::ErrorKind::InvalidInput);
    let bytes = path
        .iter()
        .map(|v| match v {
            Value::Num(n) => u8::try_from(n).map_err(|_| invalid()),
            _ => Err(invalid()),
        })
        .collect::<io::Result<Vec<_>>>()?;
    #[cfg(unix)]
    let path = {
        use std::os::unix::ffi::OsStringExt;
        PathBuf::from(std::ffi::OsString::from_vec(bytes))
    };
    #[cfg(not(unix))]
    let path = PathBuf::from(String::from_utf8(bytes).map_err(|_| invalid())?);
    Ok(path)
}

#[cfg(not(target_arch = "wasm32"))]
fn epoch_nanos(time: std::time::SystemTime) -> BigInt {
    match time.duration_since(std::time::UNIX_EPOCH) {
        Ok(d) => d.as_nanos().into(),
        Err(e) => -BigInt::from(e.duration().as_nanos()),
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn metadata(path: &[Value]) -> Response {
    use crate::recursive::branch::handlers::FileKind;
    match native_path(path).and_then(std::fs::symlink_metadata) {
        Ok(meta) => {
            let ty = meta.file_type();
            let kind = if ty.is_file() {
                FileKind::File
            } else if ty.is_dir() {
                FileKind::Dir
            } else if ty.is_symlink() {
                FileKind::Symlink
            } else {
                FileKind::Other
            };
            Response::Metadata {
                kind,
                size: meta.len(),
                readonly: meta.permissions().readonly(),
                modified: meta.modified().ok().map(epoch_nanos),
            }
        }
        Err(e) => {
            let kind = match e.kind() {
                io::ErrorKind::NotFound => FileKind::Missing,
                io::ErrorKind::PermissionDenied => FileKind::Denied,
                _ => FileKind::Other,
            };
            Response::Metadata {
                kind,
                size: 0,
                readonly: false,
                modified: None,
            }
        }
    }
}

// Outside continuation snapshots: branches in one execution share these
// buffers. Each run starts empty and only normal completion writes back.
#[derive(Default)]
pub(super) struct Files {
    #[cfg(all(feature = "hdf5-system", not(target_family = "wasm")))]
    hdf5: hdf5::Tables,
    #[cfg(all(feature = "read-streams", not(target_family = "wasm")))]
    streams: read_stream::Inputs,
    #[cfg(not(target_family = "wasm"))]
    rows: float_rows::Tables,
    #[cfg(not(target_arch = "wasm32"))]
    buffers: HashMap<std::path::PathBuf, Arc<str>>,
}

impl Files {
    pub(super) fn flush(self) -> Result<(), RunError> {
        #[cfg(not(target_arch = "wasm32"))]
        for (path, text) in self.buffers {
            std::fs::write(&path, text.as_bytes())
                .map_err(|e| host_io("ambient_set", Some(&path), e))?;
        }
        Ok(())
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn serve(
        &mut self,
        op: crate::recursive::branch::handlers::FileOp,
        path: &[Value],
        text: Option<&str>,
    ) -> Result<Response, RunError> {
        use crate::recursive::branch::handlers::FileOp;
        use std::fs;
        let native = native_path(path);
        let name = match op {
            FileOp::ReadChunk => return Err(RunError::InvalidImage),
            FileOp::Load | FileOp::ReadAt => {
                return Ok(Response::File(native.and_then(text::read).map(Some)));
            }
            FileOp::Store | FileOp::WriteAt => {
                let value = text.ok_or(RunError::InvalidImage)?;
                return Ok(Response::File(
                    native.and_then(|p| fs::write(p, value)).map(|()| None),
                ));
            }
            FileOp::AmbientTouch => {
                return Ok(Response::File(
                    native.and_then(|p| self.buffer(p).map(|_| None)),
                ));
            }
            FileOp::AmbientGet => "ambient_get",
            FileOp::AmbientSet => "ambient_set",
        };
        let path = native.map_err(|e| host_io(name, None, e))?;
        let buffer = self
            .buffer(path.clone())
            .map_err(|e| host_io(name, Some(&path), e))?;
        let reply = if op == FileOp::AmbientSet {
            *buffer = text.ok_or(RunError::InvalidImage)?.into();
            None
        } else {
            Some(buffer.clone())
        };
        Ok(Response::File(Ok(reply)))
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn buffer(&mut self, path: std::path::PathBuf) -> io::Result<&mut Arc<str>> {
        use std::collections::hash_map::Entry;
        match self.buffers.entry(path) {
            Entry::Occupied(e) => Ok(e.into_mut()),
            Entry::Vacant(e) => {
                let text = std::fs::read_to_string(e.key())?;
                Ok(e.insert(text.into()))
            }
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn host_io(name: &str, path: Option<&std::path::Path>, e: io::Error) -> RunError {
    let kind = match e.kind() {
        io::ErrorKind::NotFound => "not_found",
        io::ErrorKind::PermissionDenied => "permission_denied",
        io::ErrorKind::InvalidInput | io::ErrorKind::InvalidData => "invalid_path",
        _ => "operation_failed",
    };
    let path = path.map_or_else(|| "<invalid path>".into(), |p| p.to_string_lossy());
    RunError::Abort(format!("runtime error [yulang.host-io-error]: host operation std::io::file::file::{name} failed for {path} ({kind})").into())
}
