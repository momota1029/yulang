//! A fixed number of replaceable files in the user's cache. Both binaries
//! trust the same OS account. Authenticate the entire bounded buffer before
//! interpreting any bytes as an instruction or an operand.
use super::LIMIT;
use hmac::{Hmac, Mac};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;

pub(super) struct Slot {
    dir: PathBuf,
    path: PathBuf,
}

const KEY: &str = "key";
const TAG: usize = 32;

impl Slot {
    pub(super) fn for_entry(entry: &Path) -> Option<Self> {
        let root = cache_root()?;
        Some(Self::at(&root, entry))
    }

    pub(super) fn for_syntax(text: &str) -> Option<Self> {
        #[cfg(test)]
        let root = {
            thread_local! {
                static ROOT: tempfile::TempDir = tempfile::tempdir().unwrap();
            }
            ROOT.with(|r| r.path().join("cache"))
        };
        #[cfg(not(test))]
        let root = cache_root()?;
        let dir = root.join("yulang").join("checked");
        let index = Sha256::digest(text.as_bytes())[0];
        let path = dir.join(format!("{index:02x}.yus"));
        Some(Self { dir, path })
    }

    pub(super) fn for_library(file: &Path) -> Option<Self> {
        let mut slot = Self::for_entry(file)?;
        slot.path.set_extension("yuf");
        Some(slot)
    }

    pub(super) fn at(root: &Path, entry: &Path) -> Self {
        let dir = root.join("yulang").join("checked");
        let index = Sha256::digest(entry.as_os_str().as_encoded_bytes())[0] % 64;
        let path = dir.join(format!("{index:02x}.yuc"));
        Self { dir, path }
    }

    pub(super) fn read(&self) -> Option<Vec<u8>> {
        self.path.symlink_metadata().ok()?;
        self.directory(false)?;
        let mut data = read(&self.path, LIMIT + TAG)?;
        let end = data.len().checked_sub(TAG)?;
        let mut mac = self.mac(false)?;
        mac.update(&data[..end]);
        mac.verify_slice(&data[end..]).ok()?;
        data.truncate(end);
        Some(data)
    }

    pub(super) fn replace(&self, body: &[u8]) -> Option<()> {
        if body.len() > LIMIT {
            return None;
        }
        self.directory(true)?;
        let mut mac = self.mac(true)?;
        mac.update(body);
        let mut tmp = NamedTempFile::new_in(&self.dir).ok()?;
        tmp.write_all(body).ok()?;
        tmp.write_all(&mac.finalize().into_bytes()).ok()?;
        tmp.persist(&self.path).ok()?;
        Some(())
    }

    fn mac(&self, create: bool) -> Option<Hmac<Sha256>> {
        let path = self.dir.join(KEY);
        if create && !path.try_exists().ok()? {
            let mut key = [0; TAG];
            getrandom::fill(&mut key).ok()?;
            let mut tmp = NamedTempFile::new_in(&self.dir).ok()?;
            tmp.write_all(&key).ok()?;
            // A concurrent first writer can win. Read its key in that case.
            let _ = tmp.persist_noclobber(&path);
        }
        let key: [u8; TAG] = read(&path, TAG)?.try_into().ok()?;
        Hmac::<Sha256>::new_from_slice(&key).ok()
    }

    fn directory(&self, create: bool) -> Option<()> {
        let parent = self.dir.parent()?;
        let root = parent.parent()?;
        if create {
            dir_builder(true).create(root).ok()?;
        }
        // A shared writable cache root could replace the account's
        // private subdirectory. Do not use it even if a key is present.
        let meta = root.symlink_metadata().ok()?;
        if !meta.is_dir() || !owned(&meta, 0o022) {
            return None;
        }
        for dir in [parent, &self.dir] {
            if create {
                if let Err(e) = dir_builder(false).create(dir)
                    && e.kind() != std::io::ErrorKind::AlreadyExists
                {
                    return None;
                }
            }
            let meta = dir.symlink_metadata().ok()?;
            if !meta.is_dir() || !owned(&meta, 0o077) {
                return None;
            }
        }
        Some(())
    }
}

fn dir_builder(recursive: bool) -> fs::DirBuilder {
    let mut builder = fs::DirBuilder::new();
    builder.recursive(recursive);
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder
}

fn read(path: &Path, limit: usize) -> Option<Vec<u8>> {
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use rustix::fs::OFlags;
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags((OFlags::NOFOLLOW | OFlags::NONBLOCK).bits() as i32);
    }
    if !path.symlink_metadata().ok()?.is_file() {
        return None;
    }
    let file = options.open(path).ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() || !owned(&meta, 0o077) || meta.len() > limit as u64 {
        return None;
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    file.take(limit as u64 + 1).read_to_end(&mut bytes).ok()?;
    (bytes.len() <= limit).then_some(bytes)
}

#[cfg(unix)]
fn owned(meta: &fs::Metadata, forbidden: u32) -> bool {
    use std::os::unix::fs::MetadataExt;
    meta.uid() == rustix::process::geteuid().as_raw() && meta.mode() & forbidden == 0
}

#[cfg(windows)]
fn owned(meta: &fs::Metadata, _: u32) -> bool {
    use std::os::windows::fs::MetadataExt;
    // Use the user profile's inherited permissions. Reject reparse points.
    meta.file_attributes() & 0x400 == 0
}

#[cfg(not(any(unix, windows)))]
fn owned(_: &fs::Metadata, _: u32) -> bool {
    false
}

fn cache_root() -> Option<PathBuf> {
    #[cfg(windows)]
    let root = PathBuf::from(env::var_os("LOCALAPPDATA")?);
    #[cfg(target_os = "macos")]
    let root = env::home_dir()?.join("Library/Caches");
    #[cfg(not(any(windows, target_os = "macos")))]
    let root = env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| env::home_dir().unwrap_or_default().join(".cache"));
    root.is_absolute().then_some(root)
}
