//! Local inputs belong to one execution, outside continuation snapshots.
//! Finish the decoder or wait for the child before delivering an empty chunk.
use super::{BigInt, HashMap, RunError, Value, native_path};
use crate::recursive::branch::handlers::{ReadStreamReply as Reply, ReadStreamRequest as Request};
use flate2::read::MultiGzDecoder;
use std::fs::File;
use std::io::{self, Read};
use std::path::Path;
use std::sync::Arc;

mod sra;

#[derive(Default)]
pub(super) struct Inputs {
    last: usize,
    open: HashMap<usize, Input>,
    scratch: Vec<u8>,
}

enum Input {
    Gzip(Box<MultiGzDecoder<File>>),
    Sra(sra::Process),
    Done,
}

impl Inputs {
    pub(super) fn serve(&mut self, request: Request<'_>) -> Result<Reply, RunError> {
        match request {
            Request::Gzip(path) => self.start(path, |p| {
                Ok(Input::Gzip(Box::new(MultiGzDecoder::new(File::open(p)?))))
            }),
            Request::Sra(path) => self.start(path, |p| sra::Process::open(p).map(Input::Sra)),
            Request::Read(id) => {
                let input = self.open.get_mut(&index(id)?).ok_or_else(invalid_id)?;
                let text = match input {
                    Input::Gzip(file) => {
                        chunk(file, &mut self.scratch).map_err(|e| abort(format!("gzip: {e}")))?
                    }
                    Input::Sra(child) => child
                        .read(&mut self.scratch)
                        .map_err(|e| abort(format!("fasterq-dump: {e}")))?,
                    Input::Done => return Ok(Reply::Text("".into())),
                };
                if text.is_empty() {
                    *input = Input::Done;
                }
                Ok(Reply::Text(text))
            }
            Request::Close(id) => {
                self.open.remove(&index(id)?).ok_or_else(invalid_id)?;
                Ok(Reply::Unit)
            }
        }
    }

    fn start(
        &mut self,
        path: &[Value],
        open: impl FnOnce(&Path) -> io::Result<Input>,
    ) -> Result<Reply, RunError> {
        let path = native_path(path).map_err(abort)?;
        // Pass a local absolute file name, never an accession, URL or option.
        let path = path
            .canonicalize()
            .map_err(|e| abort(format!("{}: {e}", path.display())))?;
        if !path.is_file() {
            return Err(abort("expected a regular local file"));
        }
        let id = self
            .last
            .checked_add(1)
            .ok_or_else(|| abort("exhausted stream IDs"))?;
        let input = open(&path).map_err(|e| abort(format!("{}: {e}", path.display())))?;
        self.last = id;
        self.open.insert(id, input);
        Ok(Reply::Id(id))
    }
}

fn abort(reason: impl std::fmt::Display) -> RunError {
    RunError::Abort(format!("std::io::read_stream: {reason}").into())
}

fn invalid_id() -> RunError {
    abort("invalid stream ID")
}

fn index(id: &BigInt) -> Result<usize, RunError> {
    usize::try_from(id).map_err(|_| invalid_id())
}

// Allow the final code point to straddle a pipe read, gzip member or
// buffer boundary. An incomplete character at EOF is an error.
fn chunk(reader: &mut impl Read, scratch: &mut Vec<u8>) -> io::Result<Arc<str>> {
    const BLOCK: usize = 65536;
    scratch.resize(BLOCK + 3, 0);
    let mut n = loop {
        match reader.read(&mut scratch[..BLOCK]) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            result => break result?,
        }
    };
    loop {
        match std::str::from_utf8(&scratch[..n]) {
            Ok(text) => return Ok(text.into()),
            Err(e) if e.error_len().is_none() && n < scratch.len() => {
                reader.read_exact(&mut scratch[n..=n])?;
                n += 1;
            }
            Err(e) => return Err(io::Error::new(io::ErrorKind::InvalidData, e)),
        }
    }
}
