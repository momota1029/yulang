//! A single standard-prelude document. Always discover dependencies
//! again, including absent paths. Only a successful analysis can replace
//! the previous revision. No program or runtime values survive the edit.
use super::*;
use std::rc::Rc;
use syntax::surface::Surface;
mod headers;
#[cfg(not(target_family = "wasm"))]
mod save;
pub(super) use headers::Revision;
#[cfg(not(target_family = "wasm"))]
use save::Pending;

#[derive(Default)]
pub struct Session {
    pub(super) headers: Option<Revision>,
    files: Vec<Rc<Parsed>>,
    #[cfg(not(target_family = "wasm"))]
    pub(super) pending: Option<Box<Pending>>,
    #[cfg(test)]
    reused_files: usize,
}

impl Session {
    /// Check the current buffer against the saved versions of its imports.
    pub fn analyze(&mut self, path: &Path, text: Arc<str>) -> Analysis {
        Prelude::standard().expect("standard prelude").analyze_with(
            path,
            text,
            None,
            Some(self),
            false,
        )
    }

    /// Opening or saving a disk document may also produce a checked CLI
    /// image. The buffer and its dependencies must still match on disk.
    pub fn analyze_saved(&mut self, path: &Path, text: Arc<str>) -> Analysis {
        Prelude::standard().expect("standard prelude").analyze_with(
            path,
            text,
            None,
            Some(self),
            true,
        )
    }
}

// A lexical index, before resolving globals, publishing selected types
// or adding diagnostics. The file ordinal must match. Before resolve,
// colors::tokens numbers only this file's declarations at base first.
struct Parsed {
    surface: Surface,
    file: File,
    first: usize,
    symbols: Vec<Symbol>,
}

#[derive(Default)]
pub(super) struct Reader {
    pub index: Analysis,
    files: Option<Vec<Rc<Parsed>>>,
    #[cfg(test)]
    reused: usize,
}

impl Reader {
    pub fn new(session: Option<&Session>) -> Self {
        Self {
            files: session.map(|s| s.files.clone()),
            ..Self::default()
        }
    }

    pub fn commit(&mut self, session: &mut Session, linked: bool) {
        session.files = if linked {
            self.files.take().unwrap_or_default()
        } else {
            Vec::new()
        };
        #[cfg(test)]
        {
            session.reused_files = self.reused;
        }
    }
}

impl syntax::modules::ChildParser for Reader {
    fn disk_candidate(&mut self, path: &Path) {
        self.index.disk_candidate(path);
    }

    fn child(
        &mut self,
        lib: &Prelude,
        id: usize,
        file: &syntax::SourceFile,
        sources: Option<&syntax::modules::Sources>,
        prepared: syntax::modules::infix::ChildInput<'_, '_>,
    ) -> Result<Surface, Diagnostic> {
        let Some(files) = &mut self.files else {
            return self.index.child(lib, id, file, sources, prepared);
        };
        debug_assert_eq!(self.index.files.len(), id + 1);
        let first = self.index.symbols.len();
        if let Some(parsed) = files.get(id)
            && parsed.file.path == file.0.0
            && parsed.file.text == file.0.1
            && !parsed.surface.sites.infixes.has_imports()
        {
            let mut file = parsed.file.clone();
            if parsed.first != first {
                for id in file.tokens.iter_mut().filter_map(|t| t.symbol.as_mut()) {
                    debug_assert!((parsed.first..parsed.first + parsed.symbols.len()).contains(id));
                    *id = first + (*id - parsed.first);
                }
            }
            self.index.files.push(file);
            self.index.symbols.extend_from_slice(&parsed.symbols);
            #[cfg(test)]
            {
                self.reused += 1;
            }
            return Ok(parsed.surface.clone());
        }
        let surface = self.index.child(lib, id, file, sources, prepared)?;
        let parsed = Rc::new(Parsed {
            surface: surface.clone(),
            file: self.index.files[id + 1].clone(),
            first,
            symbols: self.index.symbols[first..].to_vec(),
        });
        if let Some(slot) = files.get_mut(id) {
            *slot = parsed;
        } else {
            files.push(parsed);
        }
        Ok(surface)
    }

    fn finish(&mut self, count: usize) {
        if let Some(files) = &mut self.files {
            files.truncate(count);
        }
    }
}

#[cfg(test)]
mod tests;
