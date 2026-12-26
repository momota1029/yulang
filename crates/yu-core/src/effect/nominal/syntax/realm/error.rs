use std::{
    fmt, io,
    path::{Path, PathBuf},
};

/// Errors shared by module linking and the native commands. Keep the path,
/// realm and requested version available to clients of the checker.
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Io(PathBuf, io::ErrorKind),
    Invalid(PathBuf, String),
    InvalidVersion(String),
    NoRelease {
        name: String,
        requested: Option<String>,
    },
    MissingPin {
        name: String,
        version: String,
    },
    Changed {
        name: String,
        version: String,
    },
    Downgrade {
        name: String,
        pinned: String,
        found: String,
    },
    Unavailable(String),
    Restore {
        name: String,
        version: String,
        cause: Box<Self>,
    },
    Conflict(PathBuf),
    Outside(PathBuf),
}

impl Error {
    pub(super) fn io(path: &Path, e: io::Error) -> Self {
        Self::Io(path.into(), e.kind())
    }
    pub(super) fn invalid(path: &Path, detail: impl Into<String>) -> Self {
        Self::Invalid(path.into(), detail.into())
    }
    pub(super) fn changed(name: &str, version: &str) -> Self {
        Self::Changed {
            name: name.into(),
            version: version.into(),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(path, kind) => write!(f, "{}: {kind}", path.display()),
            Self::Invalid(path, detail) => write!(f, "{}: {detail}", path.display()),
            Self::InvalidVersion(v) => write!(f, "invalid local realm version {v:?}"),
            Self::NoRelease { name, requested } => {
                write!(f, "no matching local realm {name}")?;
                if let Some(v) = requested {
                    write!(f, " {v}")?;
                }
                write!(f, ". Install it with 'yulang realm install PATH'")
            }
            Self::MissingPin { name, version } => write!(
                f,
                "yulang.lock requires {name} {version}. Install the missing version before running"
            ),
            Self::Changed { name, version } => write!(
                f,
                "source hash mismatch for {name} {version}. Restore the original snapshot or install the changes under a new version"
            ),
            Self::Downgrade {
                name,
                pinned,
                found,
            } => write!(
                f,
                "cannot downgrade {name} from {pinned} to {found} with --update. Change the version in the source to select an older release"
            ),
            Self::Unavailable(request) => write!(
                f,
                "no matching remote release for {request}. Use 'yulang fetch FILE' with network access to install dependencies"
            ),
            Self::Restore {
                name,
                version,
                cause,
            } => write!(
                f,
                "yulang.lock requires {name} {version}. Could not restore the recorded release. {cause}"
            ),
            Self::Conflict(path) => write!(
                f,
                "{} changed during resolution. The existing lock was preserved",
                path.display()
            ),
            Self::Outside(path) => {
                write!(f, "{}: invalid realm path or symbolic link", path.display())
            }
        }
    }
}

impl std::error::Error for Error {}
