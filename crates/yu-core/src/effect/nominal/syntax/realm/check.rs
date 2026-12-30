//! Check the exact release tree before either destination becomes visible.
//! Only main.yu is an entry. The normal linker owns all child discovery.
use super::super::{Cause, Diagnostic, ModuleError, Prelude, SourceFile};
use super::{Error, snapshot::Contents};
use std::{
    path::{Path, PathBuf},
    sync::Arc,
};

pub(super) fn check_main(root: &Path, files: &Contents) -> Result<(), Error> {
    let Some(bytes) = files.get("main.yu") else {
        return Ok(());
    };
    let entry = root.join("main.yu");
    let text: Arc<str> = std::str::from_utf8(bytes)
        .map_err(|_| Error::invalid(&entry, "source must be UTF-8"))?
        .into();
    let temp = tempfile::tempdir().map_err(|e| Error::io(root, e))?;
    let stage = temp.path().canonicalize().map_err(|e| Error::io(root, e))?;
    super::snapshot::write_files(&stage, files, root)?;

    // As for `yuami check`, imports can only read installed dependencies
    // and the lock. No initialization or lock update takes place here.
    Prelude::standard()
        .and_then(|lib| lib.check_release(text.clone(), &stage.join("main.yu")))
        .map_err(|d| {
            let entry = SourceFile(Arc::new((entry, text)));
            report(d, entry, &stage, root)
        })
}

// Keep locations in dependencies intact, including those in a different
// realm with the same relative paths. Never expose the staging directory.
fn report(mut d: Diagnostic, entry: SourceFile, stage: &Path, root: &Path) -> Error {
    let rebase = |path: &mut PathBuf| {
        if let Ok(relative) = path.strip_prefix(stage) {
            *path = root.join(relative);
        }
    };
    let source = |file: &mut Option<SourceFile>| {
        if let Some(file) = file {
            rebase(&mut Arc::make_mut(&mut file.0).0);
        }
    };
    source(&mut d.source);
    if let Some(origins) = &mut d.origins {
        source(&mut origins.actual.source);
        source(&mut origins.expected.source);
        if let Some(callee) = &mut origins.callee {
            source(&mut callee.source);
        }
    }
    if let Cause::ModuleLoad(problem) = &mut d.cause {
        match problem.as_mut() {
            ModuleError::Missing(a, b) | ModuleError::Conflict(a, b) => {
                rebase(a);
                rebase(b);
            }
            ModuleError::Io(p, _)
            | ModuleError::MissingBand(p)
            | ModuleError::BandConflict(p)
            | ModuleError::Cycle(p)
            | ModuleError::Realm(
                Error::Io(p, _) | Error::Invalid(p, _) | Error::Outside(p) | Error::Conflict(p),
            ) => rebase(p),
            ModuleError::NoDirectory(_)
            | ModuleError::RemoteNeedsFile(_)
            | ModuleError::Realm(_) => {}
        }
    }
    Error::Check(entry, Box::new(d))
}
