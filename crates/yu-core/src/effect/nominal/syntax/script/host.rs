//! Terminal interpreters for bundled host acts. An unsupported host
//! still runs pure code, user handlers and their continuations.
use super::*;
use crate::recursive::branch::handlers::{RequestKind, Response};
use num_bigint::BigInt;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Host {
    #[default]
    Native,
    Unsupported,
}

impl Host {
    pub(super) fn write(self, out: &mut impl io::Write, text: &str) -> Result<(), RunError> {
        match self {
            Host::Native => out.write_all(text.as_bytes()).map_err(RunError::Io),
            Host::Unsupported => Err(unavailable("std::io::console::out", None)),
        }
    }

    pub(super) fn serve(
        self,
        request: RequestKind<'_>,
        site: Option<&Location>,
    ) -> Result<Response, RunError> {
        match request {
            RequestKind::Clock => self
                .now()
                .map(Response::Clock)
                .ok_or_else(|| unavailable("std::time::clock", site)),
            RequestKind::Metadata(path) => {
                #[cfg(not(target_arch = "wasm32"))]
                if self == Host::Native {
                    return Ok(metadata(path));
                }
                #[cfg(target_arch = "wasm32")]
                let _ = path;
                Err(unavailable("std::io::file::file", site))
            }
            RequestKind::File { path, text } => {
                #[cfg(not(target_arch = "wasm32"))]
                if self == Host::Native {
                    return Ok(Response::File(file(path, text)));
                }
                #[cfg(target_arch = "wasm32")]
                let _ = (path, text);
                Err(unavailable("std::io::file::file", site))
            }
            RequestKind::Raise(label) => Err(RunError::Abort(
                format!("unhandled std::io::file::io_err::{label}").into(),
            )),
        }
    }

    fn now(self) -> Option<BigInt> {
        #[cfg(not(target_arch = "wasm32"))]
        if self == Host::Native {
            return Some(epoch_nanos(std::time::SystemTime::now()));
        }
        None
    }
}

// Share the immutable source tree. Only a diagnostic renders the line.
pub(super) struct Location {
    tree: rowan::GreenNode,
    start: usize,
    name_end: usize,
    call_end: usize,
}

impl Location {
    pub(super) fn at(head: &Node) -> Self {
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
        Self {
            tree: head.ancestors().last().unwrap().green().into_owned(),
            start: head.text_range().start().into(),
            name_end: end.into(),
            call_end: call.map_or(end, |n| n.text_range().end()).into(),
        }
    }

    fn render(&self) -> (String, String) {
        let source = self.tree.to_string();
        let before = &source[..self.start];
        let number = before.bytes().filter(|&c| c == b'\n').count() + 1;
        let start = before.rfind('\n').map_or(0, |x| x + 1);
        let line = source[start..].lines().next().unwrap_or_default();
        let indent = before[start..].chars().count();
        let column = indent + 1;
        let render = |end: usize| {
            let width = source[self.start..end.min(start + line.len())]
                .trim_end()
                .chars()
                .count()
                .max(1);
            format!(
                "    --> line {number}, column {column}\n    {number} | {line}\n    {} | {}{}",
                " ".repeat(number.to_string().len()),
                " ".repeat(indent),
                "^".repeat(width)
            )
        };
        (render(self.name_end), render(self.call_end))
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

#[cfg(not(target_arch = "wasm32"))]
fn file(path: &[Value], text: Option<&str>) -> io::Result<Option<Arc<str>>> {
    use std::fs;
    let path = native_path(path)?;
    match text {
        None => fs::read_to_string(path).map(|s| Some(s.into())),
        Some(text) => fs::write(path, text).map(|()| None),
    }
}
