//! Smart HTTP framing for one shallow commit. Ignore non-release refs.
//! No repository-provided URLs, helper commands or server options are used.
use super::{super::object_id, Advertisement, Tag};
use semver::Version;
use std::collections::BTreeMap;
type Result<T> = std::result::Result<T, &'static str>;

pub(super) fn advertisement(mut data: &[u8], restore: Option<&str>) -> Result<Advertisement> {
    if read(&mut data)?.trim_ascii_end() != b"# service=git-upload-pack"
        || !read(&mut data)?.is_empty()
    {
        return Err("expected a Git smart HTTP advertisement");
    }
    let mut caps = Vec::new();
    let mut tags = BTreeMap::new();
    let mut peeled = BTreeMap::new();
    let mut first = true;
    loop {
        let packet = read(&mut data)?;
        if packet.is_empty() {
            break;
        }
        let mut fields = packet
            .strip_suffix(b"\n")
            .unwrap_or(packet)
            .splitn(2, |b| *b == 0);
        let row = fields.next().unwrap();
        if first {
            caps = fields
                .next()
                .unwrap_or_default()
                .split(|b| *b == b' ')
                .collect();
            first = false;
        } else if fields.next().is_some() {
            return Err("invalid Git ref advertisement");
        }
        let Some(space) = row.iter().position(|b| *b == b' ') else {
            return Err("invalid Git ref");
        };
        let Some(name) = row[space + 1..].strip_prefix(b"refs/tags/") else {
            continue;
        };
        let Ok(name) = std::str::from_utf8(name) else {
            continue;
        };
        let plain = name.strip_suffix("^{}").unwrap_or(name);
        let Ok(v) = Version::parse(plain.strip_prefix('v').unwrap_or(plain)) else {
            continue;
        };
        let id = std::str::from_utf8(&row[..space]).map_err(|_| "invalid Git object id")?;
        if !object_id(id) {
            return Err("invalid Git object id");
        }
        let table = if name == plain {
            &mut tags
        } else {
            &mut peeled
        };
        if table.insert((v, plain), id).is_some() {
            return Err("duplicate Git tag");
        }
    }
    if !data.is_empty() || !caps.contains(&b"side-band-64k".as_slice()) {
        return Err("missing Git side-band-64k or invalid advertisement");
    }
    let length = if caps.contains(&b"object-format=sha256".as_slice()) {
        64
    } else {
        40
    };
    let mut versions = BTreeMap::new();
    for ((v, name), object) in tags {
        let commit = peeled.remove(&(v.clone(), name)).unwrap_or(object);
        if object.len() != length || commit.len() != length {
            return Err("unexpected Git object format");
        }
        // When restoring a pin, refs are only a way to request an
        // annotated tag object for this commit. Other tags do not select
        // the release, even if their current version names conflict.
        if restore.is_some_and(|wanted| wanted != commit) {
            continue;
        }
        let tag = Tag {
            object: object.into(),
            commit: commit.into(),
        };
        if versions
            .insert(v, tag)
            .is_some_and(|old| old.commit != commit)
        {
            return Err("conflicting Git tags for the same release");
        }
    }
    if !peeled.is_empty() {
        return Err("Git tag is missing its object");
    }
    Ok(Advertisement {
        tags: versions,
        shallow: caps.contains(&b"shallow".as_slice()),
        ofs_delta: caps.contains(&b"ofs-delta".as_slice()),
        progress: !caps.contains(&b"no-progress".as_slice()),
        hash_length: length,
    })
}

pub(super) fn want(ad: &Advertisement, commit: &str) -> Result<Vec<u8>> {
    if !object_id(commit) || commit.len() != ad.hash_length {
        return Err("invalid requested commit");
    }
    let object = ad
        .tags
        .values()
        .find(|t| t.commit == commit)
        .map_or(commit, |t| t.object.as_str());
    let mut want = format!("want {object} side-band-64k");
    if !ad.progress {
        want.push_str(" no-progress");
    }
    if ad.ofs_delta {
        want.push_str(" ofs-delta");
    }
    if ad.hash_length == 64 {
        want.push_str(" object-format=sha256");
    }
    want.push('\n');
    let mut packet = format!("{:04x}{want}", want.len() + 4);
    if ad.shallow {
        packet.push_str("000ddeepen 1\n");
    }
    packet.push_str("00000009done\n");
    Ok(packet.into_bytes())
}

pub(super) fn pack(mut data: &[u8]) -> Result<Vec<u8>> {
    // A depth request can add shallow lines and a flush before the NAK.
    loop {
        let line = read(&mut data)?;
        if line.trim_ascii_end() == b"NAK" {
            break;
        }
        if !line.is_empty() && !line.starts_with(b"shallow ") {
            return Err("Git server refused the requested commit");
        }
    }
    let mut result = Vec::new();
    loop {
        match read(&mut data)? {
            [] => break,
            [1, content @ ..] => result.extend_from_slice(content),
            [2, ..] => (),
            _ => return Err("Git server failed while sending objects"),
        }
    }
    if !result.starts_with(b"PACK") || !data.is_empty() {
        return Err("invalid Git pack response");
    }
    Ok(result)
}

fn read<'a>(data: &mut &'a [u8]) -> Result<&'a [u8]> {
    let invalid = "invalid Git packet length";
    let (header, body) = data.split_at_checked(4).ok_or(invalid)?;
    if !header.iter().all(u8::is_ascii_hexdigit) {
        return Err(invalid);
    }
    let n = usize::from_str_radix(std::str::from_utf8(header).map_err(|_| invalid)?, 16)
        .map_err(|_| invalid)?;
    if n == 0 {
        *data = body;
        return Ok(&[]);
    }
    if !(5..=65520).contains(&n) {
        return Err(invalid);
    }
    let (payload, remaining) = body.split_at_checked(n - 4).ok_or(invalid)?;
    *data = remaining;
    Ok(payload)
}
