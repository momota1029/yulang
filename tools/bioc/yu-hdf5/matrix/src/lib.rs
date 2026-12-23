//! Numeric HDF5 matrices shared between the interpreter and the converter.
use std::path::{Path, PathBuf};

use anyhow::{Result, ensure};
use tempfile::{NamedTempFile, TempPath};

pub mod compressed;
mod coverage;
pub mod labels;
pub mod numbers;
mod scales;
mod table;
pub use table::{Block, Table};

/// Own the temporary name until all handles have been closed. Dropping
/// the object abandons the file, including when a later operation fails.
pub struct Output {
    path: PathBuf,
    temporary: TempPath,
}

impl Output {
    pub fn new(path: &Path) -> Result<Self> {
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        ensure!(
            !path.try_exists()?,
            "output already exists: {}",
            path.display()
        );
        Ok(Self {
            path: path.to_owned(),
            temporary: NamedTempFile::new_in(parent)?.into_temp_path(),
        })
    }

    pub fn temporary(&self) -> &Path {
        &self.temporary
    }

    pub fn publish(self) -> Result<()> {
        self.temporary
            .persist_noclobber(self.path)
            .map_err(|err| err.error)?;
        Ok(())
    }
}
