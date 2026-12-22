//! Native and browser previews share three required fonts and an optional Roman family.
use std::{env, path::PathBuf, process::Command};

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
    let out = Command::new("kpsewhich").arg(name).output();
    if let Ok(output) = out
        && output.status.success()
        && let Ok(file) = String::from_utf8(output.stdout)
    {
        let path = PathBuf::from(file.trim_end());
        if path.is_file() {
            return Ok(path);
        }
    }
    Err(format!(
        "cannot locate {name} (set YUMARK_FONTS, put fonts in <prefix>/share/yulang/fonts or install kpsewhich and the font)"
    ))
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
