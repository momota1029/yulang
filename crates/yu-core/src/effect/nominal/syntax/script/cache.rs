//! A generation contains one closed program. A hit replays the ordinary
//! module selector for each occurrence in order. A search belongs to a
//! parent whose entire text has already matched, starting at the entry.
use super::cps;
use crate::effect::nominal::syntax::{
    modules::{Link, Search},
    realm::Lock,
};
use std::{
    fs,
    io::{self, Read},
    path::{Path, PathBuf},
};
mod functions;
#[cfg(feature = "pdf")]
pub(super) mod print;
mod store;
pub(in super::super) mod syntax;
pub(super) use functions::{FunctionWriter, Functions};
use store::Slot;

pub(super) struct Request<'a> {
    slot: Slot,
    path: PathBuf,
    text: &'a str,
}

// Check the private format and compiler identity before decoding even
// the source manifest. In particular the bundled programs are versioned.
const VERSION: &[u8] = concat!("YURUN03", env!("YULANG_IMAGE_BUILD")).as_bytes();
const LIMIT: usize = 4 * 1024 * 1024;

pub(super) fn enabled() -> bool {
    std::env::var_os("YUAMI_CACHE")
        .or_else(|| std::env::var_os("YULANG_CACHE"))
        .is_none_or(|s| s != "off")
}

fn absolute(path: &Path) -> Option<PathBuf> {
    let path = std::path::absolute(path).ok()?;
    #[cfg(windows)]
    let path = {
        // Editor URIs and the shell can spell the same drive as c: and C:.
        // Keep every directory and file component case-sensitive.
        let mut text = path.into_os_string().into_string().ok()?;
        if matches!(text.as_bytes(), [b'a'..=b'z', b':', ..]) {
            text[..1].make_ascii_uppercase();
        }
        PathBuf::from(text)
    };
    Some(path)
}

impl<'a> Request<'a> {
    pub(super) fn new(path: &Path, text: &'a str) -> Option<Self> {
        if text.len() > LIMIT || !enabled() {
            return None;
        }
        let path = absolute(path)?;
        let slot = Slot::for_entry(&path)?;
        Some(Self { slot, path, text })
    }

    pub(super) fn load(&self, lock: Option<&mut Lock>) -> Option<cps::Program> {
        let body = self.slot.read()?;
        // Never leak an abandoned replay's partial set of requests into
        // the ordinary checker, including after a code decoding failure.
        let mut staged = lock.as_deref().map(Lock::for_replay);
        let image = cps::Program::decode(self.matching_with_lock(&body, staged.as_mut())?)?;
        if let (Some(plan), Some(replayed)) = (lock, staged) {
            *plan = replayed;
        }
        Some(image)
    }

    fn matching<'b>(&self, body: &'b [u8]) -> Option<&'b [u8]> {
        self.matching_with_lock(body, None)
    }

    fn matching_with_lock<'b>(&self, body: &'b [u8], lock: Option<&mut Lock>) -> Option<&'b [u8]> {
        let (manifest, code): (Manifest<'_>, _) =
            postcard::take_from_bytes(body.strip_prefix(VERSION)?).ok()?;
        manifest.replay(&self.path, self.text, lock)?;
        Some(code)
    }

    // The editor still builds its own index. Avoid requesting the
    // register compiler for an unsaved or already published revision.
    pub(super) fn needs_image(&self) -> bool {
        saved(&self.path, self.text).is_some() && !self.published()
    }

    pub(super) fn published(&self) -> bool {
        self.slot
            .read()
            .is_some_and(|b| self.matching(&b).is_some())
    }

    fn manifest<'b>(&'b self, link: &'b Link) -> Option<Manifest<'b>> {
        if link.uses_typeset() {
            return None;
        }
        self.input_manifest(link)
    }

    fn input_manifest<'b>(&'b self, link: &'b Link) -> Option<Manifest<'b>> {
        let modules = link
            .sources
            .iter()
            .map(|(_, file)| Some((absolute(file)?, file.text())))
            .collect::<Option<Vec<_>>>()?;
        Some(Manifest {
            path: self.path.clone(),
            resolved: link.disk_entry.clone()?,
            text: self.text,
            searches: link.searches.clone(),
            modules,
        })
    }

    pub(super) fn current(&self, link: &Link) -> Option<()> {
        saved(&self.path, self.text)?;
        self.manifest(link)?.check(&self.path, self.text)
    }

    pub(super) fn publish(&self, link: &Link, program: &cps::Program) -> Option<()> {
        self.store(self.manifest(link)?, program)
    }

    // Both views of a partitioned, unlinked entry were checked. Match the
    // whole text on replay, including the declarations absent from the image.
    pub(super) fn publish_flat(&self, program: &cps::Program) -> Option<()> {
        let manifest = Manifest {
            path: self.path.clone(),
            resolved: self.path.canonicalize().ok()?,
            text: self.text,
            modules: Vec::new(),
            searches: Vec::new(),
        };
        self.store(manifest, program)
    }

    fn store(&self, manifest: Manifest<'_>, program: &cps::Program) -> Option<()> {
        let mut body = Buffer(VERSION.to_vec());
        postcard::to_io(&manifest, &mut body).ok()?;
        program.encode(&mut body)?;
        // Recheck the complete selection after checking. The editor
        // receiving a save notification is insufficient evidence.
        saved(&self.path, self.text)?;
        manifest.check(&self.path, self.text)?;
        self.slot.replace(&body.0)
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Manifest<'a> {
    path: PathBuf,
    resolved: PathBuf,
    text: &'a str,
    #[serde(borrow)]
    modules: Vec<(PathBuf, &'a str)>,
    searches: Vec<Search>,
}

impl Manifest<'_> {
    fn check(&self, entry: &Path, text: &str) -> Option<()> {
        self.replay(entry, text, None)
    }

    fn replay(&self, entry: &Path, text: &str, lock: Option<&mut Lock>) -> Option<()> {
        if self.path.as_os_str() != entry.as_os_str()
            || self.text != text
            || entry.canonicalize().ok()? != self.resolved
        {
            return None;
        }
        let mut modules = self.modules.iter();
        Search::replay(&self.searches, entry, lock, |path, source| {
            let (original, text) = modules.next()?;
            if path != original {
                return None;
            }
            match source {
                Some(body) => (body == *text).then_some(()),
                None => saved(path, text),
            }
        })?;
        modules.next().is_none().then_some(())
    }
}

fn saved(path: &Path, text: &str) -> Option<()> {
    if !path.metadata().ok()?.is_file() {
        return None;
    }
    let file = fs::File::open(path).ok()?;
    if !file.metadata().ok()?.is_file() {
        return None;
    }
    let mut bytes = Vec::with_capacity(text.len());
    file.take(text.len() as u64 + 1)
        .read_to_end(&mut bytes)
        .ok()?;
    (bytes == text.as_bytes()).then_some(())
}

struct Buffer(Vec<u8>);

impl io::Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > LIMIT - self.0.len() {
            return Err(io::ErrorKind::FileTooLarge.into());
        }
        self.0.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests;
