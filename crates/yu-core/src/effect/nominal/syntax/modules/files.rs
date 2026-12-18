//! §2.3. Derive both candidate directories from the lexical file path.
//! Canonical paths are used later, only for checking the active chain.
use super::{ModuleError, Path, PathBuf};

pub(super) struct Directories {
    beside: PathBuf,
    below: Option<PathBuf>,
}

impl Directories {
    pub fn for_file(file: &Path) -> Option<Self> {
        let dir = file.parent()?;
        let below = file
            .file_stem()
            .filter(|stem| *stem != "mod")
            .map(|stem| dir.join(stem));
        Some(Self {
            beside: dir.into(),
            below,
        })
    }

    pub fn inline(&self, name: &str) -> Self {
        Self {
            beside: self.beside.join(name),
            below: self.below.as_ref().map(|p| p.join(name)),
        }
    }

    // FileSearch.select_exact. Check for ambiguity before opening
    // either file. Never retry after a read or parse error.
    pub fn select(
        &self,
        name: &str,
        sources: Option<&super::Sources>,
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
