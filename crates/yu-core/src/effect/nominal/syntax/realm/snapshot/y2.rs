//! Read-only compatibility with frozen-realm-source-v2 (Y2 a58eefc31).
//! Verify the original inventory and checksum before deriving a current
//! digest over the actual bytes. Never use the v2 checksum as a lock pin.
use super::{Contents, Error, Metadata, digest};
use serde::Deserialize;
use std::path::Path;

#[derive(Deserialize)]
pub(super) struct Legacy {
    format_version: u32,
    identity: String,
    version: String,
    source_hash: u64,
    files: Vec<Member>,
}

#[derive(Deserialize)]
struct Member {
    path: String,
    source_len: usize,
    source_hash: u64,
}

impl Legacy {
    pub(super) fn verified(
        self,
        name: &str,
        version: &str,
        files: &Contents,
    ) -> Result<Metadata, Error> {
        let changed = || Error::changed(name, version);
        if self.format_version != 2 || self.version != version || self.files.len() != files.len() {
            return Err(changed());
        }
        let mut sum = Checksum::new();
        sum.field(b"frozen-realm-source-v2");
        sum.field(self.identity.as_bytes());
        // Y2 sorted PathBufs before converting separators for storage.
        let mut entries = files.iter().collect::<Vec<_>>();
        entries.sort_unstable_by_key(|&(name, _)| Path::new(name));
        for ((path, contents), entry) in entries.into_iter().zip(self.files) {
            let mut part = Checksum::new();
            part.field(contents);
            if *path != entry.path
                || contents.len() != entry.source_len
                || part.0 != entry.source_hash
            {
                return Err(changed());
            }
            sum.field(path.as_bytes());
            sum.raw(&(contents.len() as u64).to_le_bytes());
            sum.raw(&part.0.to_le_bytes());
        }
        if sum.0 != self.source_hash {
            return Err(changed());
        }
        Ok(Metadata {
            format_version: 3,
            origin: None,
            source_hash: digest(&self.identity, files),
            identity: self.identity,
            version: self.version,
        })
    }
}

struct Checksum(u64);

impl Checksum {
    fn new() -> Self {
        Self(0xcbf29ce484222325)
    }
    fn field(&mut self, bytes: &[u8]) {
        self.raw(&(bytes.len() as u64).to_le_bytes());
        self.raw(bytes);
    }
    fn raw(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x100000001b3);
        }
    }
}
