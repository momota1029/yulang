//! A source request is a numeric prefix or an exact version, never a
//! semver compatibility range. Prefer stable releases within that prefix.
use super::Error;
use semver::Version;

#[derive(Clone, Debug)]
pub(super) enum Request {
    Any,
    Major(u64),
    Minor(u64, u64),
    Exact(Version),
}

pub(super) fn release(text: &str) -> Result<Version, Error> {
    Version::parse(text).map_err(|_| Error::InvalidVersion(text.into()))
}

impl Request {
    pub(super) fn parse(text: Option<&str>) -> Result<Self, Error> {
        let Some(text) = text else {
            return Ok(Self::Any);
        };
        let invalid = || Error::InvalidVersion(text.into());
        let v = text.strip_prefix('v').ok_or_else(invalid)?;
        let number = |part: &str| {
            if part.len() > 1 && part.starts_with('0') || !part.bytes().all(|b| b.is_ascii_digit())
            {
                return Err(invalid());
            }
            part.parse::<u64>().map_err(|_| invalid())
        };
        let mut parts = v.split('.');
        let major = number(parts.next().unwrap())?;
        let Some(minor) = parts.next() else {
            return Ok(Self::Major(major));
        };
        let minor = number(minor)?;
        if parts.next().is_none() {
            Ok(Self::Minor(major, minor))
        } else {
            release(v).map(Self::Exact)
        }
    }

    pub(super) fn matches(&self, v: &Version) -> bool {
        match self {
            Self::Any => true,
            Self::Major(a) => v.major == *a,
            Self::Minor(a, b) => (v.major, v.minor) == (*a, *b),
            Self::Exact(exact) => v == exact,
        }
    }

    pub(super) fn best<'a>(&self, available: &'a [Version]) -> Option<&'a Version> {
        available
            .iter()
            .filter(|v| self.matches(v))
            .max_by_key(|v| (v.pre.is_empty(), *v))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selection_is_numeric_prefix_then_stability_then_version() {
        let mut versions: Vec<_> = [
            "1.9.2",
            "1.9.12",
            "1.10.0",
            "1.9.13-preview.1",
            "2.1.0-rc.2",
            "2.1.0-rc.10",
        ]
        .into_iter()
        .map(|s| release(s).unwrap())
        .collect();
        for _ in 0..2 {
            for (suffix, expected) in [
                (None, Some("1.10.0")),
                (Some("v1"), Some("1.10.0")),
                (Some("v1.9"), Some("1.9.12")),
                (Some("v1.9.2"), Some("1.9.2")),
                (Some("v1.9.13"), None),
                (Some("v1.9.13-preview.1"), Some("1.9.13-preview.1")),
                (Some("v2"), Some("2.1.0-rc.10")),
                (Some("v1.1"), None),
            ] {
                let request = Request::parse(suffix).unwrap();
                assert_eq!(
                    request.best(&versions).map(Version::to_string).as_deref(),
                    expected,
                    "{suffix:?}"
                );
            }
            versions.reverse();
        }
        for bad in ["v", "v01.9", "v..", "v1.*", "v1.0/../../"] {
            assert!(Request::parse(Some(bad)).is_err());
        }
    }
}
