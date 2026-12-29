//! Git smart HTTPS v0. Use the same bounded, address-checked HTTP
//! transport as the JSON index. The installed Git handles object decoding
//! in an isolated bare repository, with network protocols disabled.
mod objects;
mod wire;
use super::{BUNDLE_LIMIT, Contents, Error, INDEX_LIMIT, Method, github, https::Client};
use semver::Version;
use std::{collections::BTreeMap, path::Path};

pub(super) struct Advertisement {
    tags: BTreeMap<Version, Tag>,
    shallow: bool,
    progress: bool,
    ofs_delta: bool,
    hash_length: usize,
}

struct Tag {
    object: String,
    commit: String,
}

impl Advertisement {
    pub(super) fn entries(&self) -> BTreeMap<Version, Method> {
        self.tags
            .iter()
            .map(|(v, t)| {
                (
                    v.clone(),
                    Method::Git {
                        commit: t.commit.clone(),
                    },
                )
            })
            .collect()
    }
}

fn prefix(library: &str) -> &'static str {
    if github(library) && !library.ends_with(".git") {
        ".git"
    } else {
        ""
    }
}

pub(super) fn discover(
    http: &Client,
    library: &str,
    restore: Option<&str>,
) -> Result<Advertisement, Error> {
    let path = format!("{}/info/refs?service=git-upload-pack", prefix(library));
    let data = http.required(&path, None, INDEX_LIMIT)?;
    wire::advertisement(&data, restore).map_err(|e| Error::invalid(Path::new(library), e))
}

fn receive(
    http: &Client,
    library: &str,
    ad: &Advertisement,
    commit: &str,
) -> Result<Contents, Error> {
    let invalid = |e| Error::invalid(Path::new(library), e);
    let request = wire::want(ad, commit).map_err(invalid)?;
    let path = format!("{}/git-upload-pack", prefix(library));
    let response = http.required(&path, Some(&request), BUNDLE_LIMIT)?;
    let pack = wire::pack(&response).map_err(invalid)?;
    objects::sources(library, commit, &pack)
}

pub(super) fn download(
    http: &Client,
    library: &str,
    advertised: Option<&Advertisement>,
    commit: &str,
) -> Result<Contents, Error> {
    let discovered;
    let ad = match advertised {
        Some(ad) => ad,
        None => {
            discovered = discover(http, library, Some(commit))?;
            &discovered
        }
    };
    receive(http, library, ad, commit)
}

#[cfg(test)]
mod tests;
