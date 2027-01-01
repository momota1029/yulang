//! A static site needs only yulang.json and one immutable UTF-8 JSON
//! document per release. The index never supplies a URL or a file name.
use super::{
    super::{
        Error,
        lock::directory_lock,
        manifest::{self, MANIFEST, Release},
        snapshot::{Contents, Snapshot, read_sources},
        version,
    },
    BUNDLE_LIMIT, INDEX_LIMIT, Method, Origin, validate,
};
use semver::Version;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};

pub(super) const INDEX: &str = "yulang.json";

/// Append a version without publishing, installing or executing the source.
pub fn pack(root: &Path, out: &Path) -> Result<PathBuf, Error> {
    let root = root.canonicalize().map_err(|e| Error::io(root, e))?;
    let release = Release::read(&root, None)?;
    let version = version::release(&release.version)?;
    let registry = manifest::storage("realms", false)?;
    let mut files = read_sources(&root, Some(&registry), true)?;
    files.insert(MANIFEST.into(), release.frozen);
    validate(&files)?;
    super::super::check::check_main(&root, &files)?;
    let mut cache = crate::effect::nominal::syntax::script::cached_syntax::Batch::default();
    let mut bundle = Bundle {
        format: 2,
        version: release.version,
        files: files
            .into_iter()
            .map(|(path, data)| {
                let text = String::from_utf8(data).expect("validated UTF-8");
                let syntax = if path.ends_with(".yu") {
                    cache.pack(&text)
                } else {
                    None
                };
                Member { path, text, syntax }
            })
            .collect(),
    };
    let path = out.join(format!("{version}.json"));
    let bytes = encode(&path, &bundle, BUNDLE_LIMIT).or_else(|e| {
        if !bundle.files.iter().any(|m| m.syntax.is_some()) {
            return Err(e);
        }
        for member in &mut bundle.files {
            member.syntax = None;
        }
        encode(&path, &bundle, BUNDLE_LIMIT)
    })?;
    fs::create_dir_all(out).map_err(|e| Error::io(out, e))?;
    let _guard = directory_lock(out)?;
    let index = out.join(INDEX);
    let mut entries = if manifest::regular(&index)? {
        let mut data = Vec::new();
        fs::File::open(&index)
            .and_then(|f| f.take(INDEX_LIMIT as u64 + 1).read_to_end(&mut data))
            .map_err(|e| Error::io(&index, e))?;
        catalogue(&index, &data)?
    } else {
        BTreeMap::new()
    };
    if entries.contains_key(&version) || manifest::regular(&path)? {
        return Err(Error::invalid(
            &path,
            "release already exists; choose a new version",
        ));
    }
    entries.insert(version, checksum(&bytes));
    let list = Index {
        format: 1,
        versions: entries
            .into_iter()
            .map(|(v, sha256)| Entry {
                version: v.to_string(),
                sha256,
            })
            .collect(),
    };
    let data = encode(&index, &list, INDEX_LIMIT)?;
    let prepared = stage(out, &data)?;
    // If publication is interrupted between the two renames, clients
    // still see a complete old index. Never overwrite a release.
    stage(out, &bytes)?
        .persist_noclobber(&path)
        .map_err(|e| Error::io(&path, e.error))?;
    prepared
        .persist(&index)
        .map_err(|e| Error::io(&index, e.error))?;
    Ok(path)
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Index {
    format: u32,
    versions: Vec<Entry>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    version: String,
    sha256: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Bundle {
    format: u32,
    version: String,
    files: Vec<Member>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Member {
    path: String,
    text: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    syntax: Option<String>,
}

fn stage(dir: &Path, data: &[u8]) -> Result<tempfile::NamedTempFile, Error> {
    let mut f = tempfile::NamedTempFile::new_in(dir).map_err(|e| Error::io(dir, e))?;
    f.write_all(data)
        .and_then(|()| f.as_file().sync_all())
        .map_err(|e| Error::io(dir, e))?;
    Ok(f)
}

fn encode(path: &Path, value: &impl Serialize, limit: usize) -> Result<Vec<u8>, Error> {
    let mut data =
        serde_json::to_vec_pretty(value).map_err(|e| Error::invalid(path, e.to_string()))?;
    data.push(b'\n');
    if data.len() > limit {
        return Err(Error::invalid(path, "encoded document exceeds limit"));
    }
    Ok(data)
}

fn checksum(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}

pub(super) fn catalogue(path: &Path, data: &[u8]) -> Result<BTreeMap<Version, String>, Error> {
    if data.len() > INDEX_LIMIT {
        return Err(Error::invalid(path, "version index exceeds limit"));
    }
    let index: Index =
        serde_json::from_slice(data).map_err(|e| Error::invalid(path, e.to_string()))?;
    if index.format != 1 {
        return Err(Error::invalid(path, "unsupported version index format"));
    }
    let mut entries = BTreeMap::new();
    for entry in index.versions {
        let v = version::release(&entry.version).map_err(|e| super::version_error(path, e))?;
        if entry.sha256.len() != 64
            || !entry
                .sha256
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            || entries.insert(v, entry.sha256).is_some()
        {
            return Err(Error::invalid(
                path,
                "invalid SHA-256 or duplicate release in version index",
            ));
        }
    }
    Ok(entries)
}

pub(super) fn decode(
    library: &str,
    version: &str,
    data: &[u8],
    expected: &str,
) -> Result<Snapshot, Error> {
    let path = Path::new(library);
    if data.len() > BUNDLE_LIMIT {
        return Err(Error::invalid(path, "release exceeds limit"));
    }
    if expected != checksum(data) {
        return Err(Error::changed(library, version));
    }
    let doc: Bundle =
        serde_json::from_slice(data).map_err(|e| Error::invalid(path, e.to_string()))?;
    if !matches!(doc.format, 1 | 2) || doc.version != version {
        return Err(Error::invalid(path, "unexpected release format or version"));
    }
    let mut files = Contents::new();
    let mut syntax = std::collections::BTreeMap::new();
    for member in doc.files {
        if let Some(tape) = member.syntax {
            if doc.format != 2 || !member.path.ends_with(".yu") {
                return Err(Error::invalid(path, "unexpected syntax in release"));
            }
            syntax.insert(member.path.clone(), tape);
        }
        if files
            .insert(member.path, member.text.into_bytes())
            .is_some()
        {
            return Err(Error::invalid(path, "duplicate file in release"));
        }
    }
    let mut release = Snapshot::remote(
        files,
        version,
        Origin {
            library: library.into(),
            source: Method::Static {
                sha256: expected.into(),
            },
        },
    )?;
    release.syntax = syntax;
    Ok(release)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn invalid_paths_or_duplicate_members_never_reach_the_installer() {
        let try_path = |name: &str| {
            let bytes = serde_json::to_vec(&json!({
                "format":1,"version":"1.0.0","files":[
                    {"path":"realm.toml","text":"[realm]\nname=\"theme\"\n"},
                    {"path":name,"text":"pub value = 1\n"}
                ]
            }))
            .unwrap();
            decode("code.example.org/tool", "1.0.0", &bytes, &checksum(&bytes))
        };
        assert!(try_path("child/例.yu").is_ok());
        for name in [
            "realm.toml",
            "/tmp/escaped.yu",
            "../evil.yu",
            "a/../b.yu",
            "a//b.yu",
            "a/./x.yu",
            "c:\\abs.yu",
            "nul.yu",
            "bad\0name.yu",
            "u.yu:alt",
            ".git/x.yu",
            "target/x.yu",
            ".yulang/name.yu",
            "payload.zip",
            "snapshot.json",
        ] {
            assert!(try_path(name).is_err(), "{name}");
        }
    }

    #[test]
    fn malformed_releases_identify_the_dependency_and_version() {
        for files in [
            json!([]),
            json!([{"path":"realm.toml","text":"[realm]\nname='tool'\nversion='2.0.0'\n"}]),
        ] {
            let bytes = serde_json::to_vec(&json!({
                "format":1, "version":"1.0.0", "files":files
            }))
            .unwrap();
            assert!(matches!(
                decode("site.test/x", "1.0.0", &bytes, &checksum(&bytes)),
                Err(Error::Invalid(path, _)) if path == Path::new("site.test/x@1.0.0/realm.toml")
            ));
        }
    }

    #[test]
    fn reject_invalid_indexes_and_payload_versions() {
        let row = json!({"version":"1.0.0","sha256":"a".repeat(64)});
        for doc in [
            json!({"format":1,"versions":[row,row]}),
            json!({"format":1,"versions":[{"version":"../x","sha256":"a".repeat(64)}]}),
            json!({"format":1,"versions":[{"version":"1.0.0","sha256":"a".repeat(63)}]}),
            json!({"format":1,"versions":[{"version":"1.0.0","sha256":"a".repeat(64),"url":"file:///x"}]}),
        ] {
            assert!(catalogue(Path::new(INDEX), doc.to_string().as_bytes()).is_err());
        }
        let bytes=br#"{"format":1,"version":"1.0.1","files":[{"path":"realm.toml","text":"[realm]\nname=\"test\""}]}"#;
        assert!(decode("site.test/x", "1.0.0", bytes, &checksum(bytes)).is_err());
        assert!(decode("site.test/x", "1.0.1", bytes, &"b".repeat(64)).is_err());
        assert!(Release::remote(b"[realm]\nname='tool'\nversion='1.0.1'\n", "1.0.0").is_err());
        assert!(Release::remote(b"[realm]\nname='tool'\n", "1.0.0").is_ok());
    }
}
