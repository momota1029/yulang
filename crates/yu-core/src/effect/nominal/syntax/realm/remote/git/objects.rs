//! Import a bounded pack into a fresh bare object store. Resolve only
//! validated hexadecimal ids. Never check out, run a filter or follow a
//! submodule, and do not read the caller's Git configuration.
use super::super::{Contents, Error, FILE_LIMIT, SOURCE_LIMIT, include, object_id, valid_relative};
use std::{
    env,
    io::{Read, Seek, Write},
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

pub(super) fn sources(library: &str, commit: &str, pack: &[u8]) -> Result<Contents, Error> {
    let source = Path::new(library);
    let work = tempfile::tempdir().map_err(|e| Error::io(source, e))?;
    let repo = Bare {
        dir: work.path(),
        source,
    };
    let format = if commit.len() == 64 {
        "--object-format=sha256"
    } else {
        "--object-format=sha1"
    };
    repo.run(
        &["init", "--bare", "--quiet", "--template=", format],
        &[],
        1024,
    )?;
    repo.run(
        &["index-pack", "--stdin", "--threads=1", "--fsck-objects"],
        pack,
        1024,
    )?;
    if repo.run(&["cat-file", "-t", commit], &[], 128)? != b"commit\n" {
        return Err(Error::invalid(source, "Git release must identify a commit"));
    }
    let tree = repo.run(
        &["ls-tree", "--full-tree", "-r", "-l", "-z", commit],
        &[],
        8 * 1024 * 1024,
    )?;
    let members = members(source, &tree)?;
    let mut ids = String::new();
    let mut size = 0;
    for item in &members {
        ids.push_str(item.id);
        ids.push('\n');
        size += item.size + 128;
    }
    let bytes = repo.run(&["cat-file", "--batch"], ids.as_bytes(), size)?;
    let mut data = bytes.as_slice();
    let mut files = Contents::new();
    let bad = || Error::invalid(source, "inconsistent Git blob");
    for item in members {
        let header = format!("{} blob {}\n", item.id, item.size);
        let rest = data.strip_prefix(header.as_bytes()).ok_or_else(bad)?;
        let (text, tail) = rest.split_at_checked(item.size).ok_or_else(bad)?;
        data = tail.strip_prefix(b"\n").ok_or_else(bad)?;
        if files.insert(item.name.to_owned(), text.to_vec()).is_some() {
            return Err(bad());
        }
    }
    if !data.is_empty() {
        return Err(bad());
    }
    Ok(files)
}

struct Blob<'a> {
    id: &'a str,
    name: &'a str,
    size: usize,
}

fn members<'a>(source: &Path, tree: &'a [u8]) -> Result<Vec<Blob<'a>>, Error> {
    let mut items = Vec::new();
    let mut left = SOURCE_LIMIT;
    let invalid = || Error::invalid(source, "invalid Git tree member");
    for member in tree.split(|b| *b == 0).filter(|part| !part.is_empty()) {
        let tab = member
            .iter()
            .position(|b| *b == b'\t')
            .ok_or_else(invalid)?;
        let raw = &member[tab + 1..];
        if !raw.ends_with(b".yu") && raw != b"realm.toml" && raw != b"yulang.lock" {
            continue;
        }
        let name = std::str::from_utf8(raw).map_err(|_| invalid())?;
        if !include(name) {
            continue;
        }
        let header = std::str::from_utf8(&member[..tab]).map_err(|_| invalid())?;
        let mut fields = header.split_ascii_whitespace();
        if !matches!(fields.next(), Some("100644" | "100755"))
            || fields.next() != Some("blob")
            || !valid_relative(name)
        {
            return Err(Error::Outside(name.into()));
        }
        let id = fields
            .next()
            .filter(|id| object_id(id))
            .ok_or_else(invalid)?;
        let size = fields
            .next()
            .and_then(|n| n.parse::<usize>().ok())
            .ok_or_else(invalid)?;
        left = left
            .checked_sub(size)
            .ok_or_else(|| Error::invalid(source, "Git sources exceed size limit"))?;
        if items.len() >= FILE_LIMIT {
            return Err(Error::invalid(source, "too many Git sources"));
        }
        items.push(Blob { id, name, size });
    }
    Ok(items)
}

struct Bare<'a> {
    dir: &'a Path,
    source: &'a Path,
}

impl Bare<'_> {
    fn run(&self, args: &[&str], input: &[u8], limit: usize) -> Result<Vec<u8>, Error> {
        let io = |e| Error::io(self.dir, e);
        let failed = |msg: &str| Error::invalid(self.source, format!("git {}: {msg}", args[0]));
        let mut cmd = Command::new("git");
        cmd.env_clear()
            .current_dir(self.dir)
            .env("HOME", self.dir)
            .env("XDG_CONFIG_HOME", self.dir)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", self.dir.join("no-config"))
            .env("GIT_TERMINAL_PROMPT", "0")
            .env("GIT_NO_REPLACE_OBJECTS", "1")
            .env("GIT_ALLOW_PROTOCOL", "")
            .env("GIT_ATTR_NOSYSTEM", "1");
        for key in ["PATH", "SYSTEMROOT", "WINDIR", "TMP", "TEMP", "TMPDIR"] {
            if let Some(value) = env::var_os(key) {
                cmd.env(key, value);
            }
        }
        let stdin = if input.is_empty() {
            Stdio::null()
        } else {
            let mut file = tempfile::tempfile_in(self.dir).map_err(io)?;
            file.write_all(input)
                .and_then(|()| file.rewind())
                .map_err(io)?;
            Stdio::from(file)
        };
        let mut child = cmd
            .args(args)
            .stdin(stdin)
            .stderr(Stdio::null())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| failed(&format!("could not start Git ({e})")))?;
        let stdout = child.stdout.take().unwrap();
        let start = Instant::now();
        let output = std::thread::scope(|scope| {
            let reader = scope.spawn(move || {
                let mut data = Vec::new();
                stdout
                    .take(limit as u64 + 1)
                    .read_to_end(&mut data)
                    .map(|_| data)
            });
            let status = loop {
                match child.try_wait() {
                    Ok(Some(status)) => break status,
                    Ok(None) if start.elapsed() < Duration::from_secs(30) => {
                        std::thread::sleep(Duration::from_millis(3))
                    }
                    _ => {
                        let _ = child.kill();
                        let _ = child.wait();
                        return Err(failed("process timeout or wait failure"));
                    }
                }
            };
            let data = reader
                .join()
                .map_err(|_| failed("output reader failed"))?
                .map_err(io)?;
            if data.len() > limit {
                return Err(failed("output exceeds limit"));
            }
            if !status.success() {
                return Err(failed("could not validate the Git release"));
            }
            Ok(data)
        })?;
        Ok(output)
    }
}
