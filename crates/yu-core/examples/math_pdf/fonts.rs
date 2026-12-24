//! Native and browser previews share three required fonts and an optional Roman family.
use std::{collections::HashMap, env, path::PathBuf, process::Command, sync::LazyLock};

pub const SCRIPT: &str = "STIXTwoMath-Regular.otf";

// Optional. Never start a TeX subprocess solely for unused script capitals.
pub fn script(dir: Option<&std::path::Path>) -> Option<Vec<u8>> {
    let dir = dir
        .map(PathBuf::from)
        .or_else(|| {
            env::var_os("YUMARK_FONTS")
                .filter(|d| !d.is_empty())
                .map(PathBuf::from)
        })
        .or_else(|| {
            Some(
                env::current_exe()
                    .ok()?
                    .parent()?
                    .parent()?
                    .join("share/yulang/fonts"),
            )
        })?;
    std::fs::read(dir.join(SCRIPT)).ok()
}

pub const MATH: &str = "latinmodern-math.otf";
pub const BODY: [&str; 2] = ["HaranoAjiMincho-Regular.otf", "HaranoAjiGothic-Medium.otf"];

pub fn locate(name: &str) -> Result<PathBuf, String> {
    if let Some(directory) = env::var_os("YUMARK_FONTS").filter(|d| !d.is_empty()) {
        let path = PathBuf::from(directory).join(name);
        return path
            .is_file()
            .then_some(path)
            .ok_or_else(|| format!("missing {name} in YUMARK_FONTS"));
    }
    if let Ok(executable) = env::current_exe()
        && let Some(prefix) = executable.parent().and_then(|bin| bin.parent())
    {
        let path = prefix.join("share/yulang/fonts").join(name);
        if path.is_file() {
            return Ok(path);
        }
    }
    static KNOWN: LazyLock<HashMap<String, PathBuf>> = LazyLock::new(|| kpsewhich(&known()));
    let found = if known().contains(&name) {
        KNOWN.get(name).cloned()
    } else {
        kpsewhich(&[name]).remove(name)
    };
    if let Some(path) = found.filter(|path| path.is_file()) {
        return Ok(path);
    }
    Err(format!(
        "cannot locate {name} (set YUMARK_FONTS, put fonts in <prefix>/share/yulang/fonts or install kpsewhich and the font)"
    ))
}

// Every face a renderer may request, so that one process answers for all.
fn known() -> Vec<&'static str> {
    use super::texts::{JAPANESE, OPTIONAL, ROMAN};
    let mut names = vec![MATH];
    names.extend(BODY);
    let families = [&ROMAN[..], &JAPANESE[..]].into_iter().chain(OPTIONAL);
    names.extend(families.flatten().map(|(name, _)| *name));
    names.sort_unstable();
    names.dedup();
    names
}

// Each start reads the whole TeX file database. A missing name leaves an empty
// line and a failing exit status, while the paths of the others are printed.
fn kpsewhich(names: &[&str]) -> HashMap<String, PathBuf> {
    let Ok(output) = Command::new("kpsewhich").args(names).output() else {
        return HashMap::new();
    };
    by_name(&String::from_utf8_lossy(&output.stdout))
}

fn by_name(paths: &str) -> HashMap<String, PathBuf> {
    paths
        .lines()
        .map(|line| PathBuf::from(line.trim_end()))
        .filter_map(|path| Some((path.file_name()?.to_str()?.to_owned(), path)))
        .collect()
}

// Never return a partial family. An explicitly selected editor directory
// may contain all the fonts even when TeX is not installed.
pub fn roman(directory: Option<&std::path::Path>) -> Option<[Vec<u8>; 5]> {
    let mut family = Vec::new();
    for (name, _) in super::texts::ROMAN {
        let path = directory
            .map(|dir| dir.join(name))
            .filter(|path| path.is_file())
            .or_else(|| locate(name).ok())?;
        family.push(std::fs::read(path).ok()?);
    }
    if !super::texts::roman_faces(&family) {
        return None;
    }
    family.try_into().ok()
}

pub fn japanese(directory: Option<&std::path::Path>) -> Option<Vec<Vec<u8>>> {
    let mut family = Vec::new();
    for (name, _) in super::texts::JAPANESE {
        let path = directory
            .map(|dir| dir.join(name))
            .filter(|p| p.is_file())
            .or_else(|| locate(name).ok())?;
        family.push(std::fs::read(path).ok()?);
    }
    for names in super::texts::OPTIONAL {
        let extra = names
            .iter()
            .map(|(name, _)| {
                let path = directory
                    .map(|dir| dir.join(name))
                    .filter(|p| p.is_file())
                    .or_else(|| locate(name).ok())?;
                std::fs::read(path).ok()
            })
            .collect::<Option<Vec<_>>>();
        if let Some(extra) = extra.filter(|data| super::texts::matches_family(data, names)) {
            family.extend(extra);
        }
    }
    super::texts::extended_fonts(&family)
        .is_some()
        .then_some(family)
}

#[allow(unused_imports)]
pub use super::measure::SYMBOLS;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_query_covers_every_family_and_skips_missing_faces() {
        let names = known();
        for name in [MATH, BODY[0], BODY[1], SCRIPT, "lmroman7-regular.otf"] {
            assert!(names.contains(&name), "{name}");
        }
        assert!(names.windows(2).all(|pair| pair[0] < pair[1]));
        // kpsewhich prints an empty line in place of a missing face.
        let found = by_name("/tex/a b/lmroman10-bold.otf\n\n/tex/latinmodern-math.otf\r\n");
        assert_eq!(found.len(), 2);
        assert_eq!(
            found["lmroman10-bold.otf"],
            PathBuf::from("/tex/a b/lmroman10-bold.otf")
        );
        assert_eq!(found[MATH], PathBuf::from("/tex/latinmodern-math.otf"));
        assert!(!found.contains_key(BODY[0]));
    }
}
