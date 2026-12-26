//! Host-qualified realms (§2.7). The resolver consumes the same verified
//! source map for Git, static HTTPS and already installed remote releases.
mod git;
mod https;
mod resolve;
mod site;
pub(super) use resolve::{Session, Store};

use super::{
    Error,
    manifest::{self, LOCK, MANIFEST},
    snapshot::Contents,
};
use serde::{Deserialize, Serialize};
pub use site::pack;
use std::path::Path;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Origin {
    pub library: String,
    pub source: Method,
}

impl Origin {
    pub(super) fn valid_for(&self, library: &str) -> bool {
        self.library == library && self.source.valid_for(library)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "method", rename_all = "lowercase", deny_unknown_fields)]
pub(super) enum Method {
    Static { sha256: String },
    Git { commit: String },
}

impl Method {
    pub(super) fn valid_for(&self, library: &str) -> bool {
        if yu_syntax::remote_library(library).as_deref() != Some(library) {
            return false;
        }
        match self {
            Self::Static { sha256 } => {
                !github(library)
                    && sha256.len() == 64
                    && sha256
                        .bytes()
                        .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            }
            Self::Git { commit } => object_id(commit),
        }
    }
}

fn version_error(path: &Path, err: Error) -> Error {
    match err {
        Error::InvalidVersion(v) => {
            Error::invalid(path, format!("invalid remote realm version {v:?}"))
        }
        e => e,
    }
}

fn github(library: &str) -> bool {
    matches!(library.split(['/', ':']).next(), Some("github.com"))
}

fn object_id(id: &str) -> bool {
    matches!(id.len(), 40 | 64)
        && id
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
        && id.bytes().any(|b| b != b'0')
}

// Bound the wire input as well as the decoded tree. File names are never
// joined to a directory until all the members have passed these checks.
const INDEX_LIMIT: usize = 4 * 1024 * 1024;
const BUNDLE_LIMIT: usize = 64 * 1024 * 1024;
const FILE_LIMIT: usize = 16_384;
const SOURCE_LIMIT: usize = 32 * 1024 * 1024;

fn include(path: &str) -> bool {
    matches!(path, MANIFEST | LOCK)
        || (path.ends_with(".yu")
            && !path
                .split('/')
                .any(|part| matches!(part, "target" | ".yulang" | ".git")))
}

fn valid_relative(path: &str) -> bool {
    if !include(path) || path.len() > 4096 || path.split('/').count() > 128 {
        return false;
    }
    path.split('/').all(|part| {
        let stem = part
            .split('.')
            .next()
            .unwrap_or_default()
            .trim_end()
            .to_ascii_uppercase();
        manifest::segment(part)
            && !part.ends_with([' ', '.'])
            && !part
                .chars()
                .any(|c| c.is_control() || matches!(c, '<' | '>' | '"' | '|' | '?' | '*'))
            && !matches!(
                stem.as_str(),
                "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$"
            )
            && !(stem.len() == 4
                && (stem.starts_with("COM") || stem.starts_with("LPT"))
                && stem.as_bytes()[3].is_ascii_digit())
    })
}

pub(super) fn validate(files: &Contents) -> Result<(), Error> {
    if !files.contains_key(MANIFEST) {
        return Err(Error::invalid(Path::new(MANIFEST), "missing realm.toml"));
    }
    let mut left = SOURCE_LIMIT;
    if files.len() > FILE_LIMIT {
        return Err(Error::invalid(
            Path::new(MANIFEST),
            "too many files in release",
        ));
    }
    for (path, bytes) in files {
        if !valid_relative(path) {
            return Err(Error::Outside(path.into()));
        }
        let path = Path::new(path);
        left = left
            .checked_sub(bytes.len())
            .ok_or_else(|| Error::invalid(path, "source size exceeds limit"))?;
        std::str::from_utf8(bytes).map_err(|_| Error::invalid(path, "source must be UTF-8"))?;
    }
    Ok(())
}
