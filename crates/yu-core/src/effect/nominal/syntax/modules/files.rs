//! §2.3. Derive both candidate directories from the lexical file path.
//! Canonical paths are used later, only for checking the active chain.
use super::super::{SourceFile, surface::Surface};
use super::{Diagnostic, ModuleError, Path, PathBuf};

// Syntax discovery and linking must agree about cycles, including the
// current unsaved entry and lexical paths that alias the same disk file.
pub(super) fn identity(path: &Path, sources: Option<&super::Sources>) -> std::io::Result<PathBuf> {
    if sources.is_some() {
        Ok(path.to_owned())
    } else {
        path.canonicalize()
    }
}

pub(super) struct Directories {
    beside: PathBuf,
    below: Option<PathBuf>,
    #[cfg(not(target_family = "wasm"))]
    source: usize,
    #[cfg(not(target_family = "wasm"))]
    within: PathBuf,
}

impl Directories {
    pub fn for_file(file: &Path, _source: usize) -> Option<Self> {
        let dir = file.parent()?;
        let below = file
            .file_stem()
            .filter(|stem| *stem != "mod")
            .map(|stem| dir.join(stem));
        Some(Self {
            #[cfg(not(target_family = "wasm"))]
            source: _source,
            #[cfg(not(target_family = "wasm"))]
            within: PathBuf::new(),
            beside: dir.into(),
            below,
        })
    }

    pub fn inline(&self, name: &str) -> Self {
        Self {
            #[cfg(not(target_family = "wasm"))]
            source: self.source,
            #[cfg(not(target_family = "wasm"))]
            within: self.within.join(name),
            beside: self.beside.join(name),
            below: self.below.as_ref().map(|p| p.join(name)),
        }
    }

    #[cfg(not(target_family = "wasm"))]
    pub(super) fn search(&self, name: &str, resolved: &Path) -> Search {
        Search {
            source: self.source,
            within: self.within.clone(),
            name: name.to_owned(),
            resolved: resolved.to_owned(),
        }
    }

    // FileSearch.select_exact. Check for ambiguity before opening
    // either file. Never retry after a read or parse error.
    pub fn select(
        &self,
        name: &str,
        sources: Option<&super::Sources>,
        mut disk_candidate: impl FnMut(&Path),
    ) -> Result<PathBuf, ModuleError> {
        let forms = |dir: &Path| {
            let base = dir.join(name);
            [base.with_extension("yu"), base.join("mod.yu")]
        };
        let mut found = None;
        for dir in std::iter::once(self.beside.as_path()).chain(self.below.as_deref()) {
            for path in forms(dir) {
                let exists = if let Some(files) = sources {
                    files.contains_key(&path)
                } else {
                    disk_candidate(&path);
                    match path.metadata() {
                        Ok(meta) => meta.is_file(),
                        Err(e)
                            if matches!(
                                e.kind(),
                                std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                            ) =>
                        {
                            false
                        }
                        Err(e) => return Err(ModuleError::Io(path, e.kind())),
                    }
                };
                if exists {
                    if let Some(first) = found {
                        return Err(ModuleError::Conflict(first, path));
                    }
                    found = Some(path);
                }
            }
        }
        found.ok_or_else(|| {
            let [flat, nested] = forms(&self.beside);
            ModuleError::Missing(flat, nested)
        })
    }
}

/// One successful disk lookup, in preorder. Slot zero is the entry,
/// so the referring file has already been checked on replay. Derive
/// the candidate directories from its current lexical path again.
#[cfg(not(target_family = "wasm"))]
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(in super::super) struct Search {
    source: usize,
    within: PathBuf,
    name: String,
    resolved: PathBuf,
}

#[cfg(not(target_family = "wasm"))]
impl Search {
    pub(in super::super) fn repeat(&self, files: &[PathBuf]) -> Option<PathBuf> {
        use std::path::Component;
        let mut folder = Directories::for_file(files.get(self.source)?, self.source)?;
        for part in self.within.components() {
            let Component::Normal(name) = part else {
                return None;
            };
            folder = folder.inline(name.to_str()?);
        }
        if !matches!(Path::new(&self.name).file_name(), Some(name) if name == self.name.as_str()) {
            return None;
        }
        let path = folder.select(&self.name, None, |_| {}).ok()?;
        (path.canonicalize().ok()? == self.resolved).then_some(path)
    }
}

/// Projected syntax for one session with a fixed prelude. Keep separate
/// roots for separate occurrences, even if two paths reach the same file.
#[derive(Default)]
pub(in super::super) struct ParsedFiles(Vec<(SourceFile, Surface)>);

impl ParsedFiles {
    pub(in super::super) fn surfaces(&self) -> impl Iterator<Item = &Surface> {
        self.0.iter().map(|(_, surface)| surface)
    }

    pub(super) fn truncate(&mut self, count: usize) {
        self.0.truncate(count);
    }

    #[cfg(test)]
    pub(in super::super) fn roots(&self) -> Vec<super::Node> {
        self.0
            .iter()
            .map(|(_, surface)| surface.root.clone())
            .collect()
    }

    pub(super) fn read(
        &mut self,
        i: usize,
        file: &SourceFile,
        parse: impl FnOnce() -> Result<Surface, Diagnostic>,
    ) -> Result<Surface, Diagnostic> {
        if let Some((old, surface)) = self.0.get(i)
            && old == file
            && !surface.sites.infixes.has_imports()
        {
            return Ok(surface.clone());
        }
        let surface = parse()?;
        let entry = (file.clone(), surface.clone());
        if i == self.0.len() {
            self.0.push(entry);
        } else {
            self.0[i] = entry;
        }
        Ok(surface)
    }
}
