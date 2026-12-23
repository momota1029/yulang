//! Only native file runners may open files beside the manuscript.
//! A repeated image is loaded and budgeted once across slide steps.
use super::super::{
    raster::{Budget, Raster},
    scene::{Scene, valid_image_name},
};
use std::{collections::BTreeMap, fs, io::Read, path::Path};

pub type Images = BTreeMap<String, Raster>;

pub fn load(scene: &Scene, source: &Path, output: &Path) -> Result<Images, String> {
    read_images(
        scene.images().map(|image| image.name.as_str()),
        source,
        output,
    )
}

/// Load only well-formed graphic records beside this manuscript. A repeated
/// graphic is decoded once, with the same limits as a slide attachment.
pub fn prepare(
    commands: &mut String,
    source: &Path,
    output: &Path,
) -> Result<Option<Images>, String> {
    use super::super::scene::graphic;
    if !commands.contains("graphic ") {
        return Ok(None);
    }
    let names = commands.lines().filter_map(|line| {
        line.strip_prefix("slide-image ")
            .or_else(|| {
                super::super::scene::viewport::Viewport::parse(line.strip_prefix("slide-picture ")?)
                    .ok()
                    .map(|(_, name)| name)
            })
            .or_else(|| {
                graphic::Graphic::parse(line.strip_prefix("graphic ")?)
                    .ok()
                    .map(|g| g.name)
            })
    });
    let images = read_images(names, source, output)?;
    graphic::measure(commands, |name| images.get(name).map(|r| r.size));
    Ok(Some(images))
}

fn read_images<'a>(
    names: impl Iterator<Item = &'a str>,
    source: &Path,
    output: &Path,
) -> Result<Images, String> {
    let mut out = Images::new();
    let mut budget = Budget::default();
    for name in names {
        if !valid_image_name(name) {
            return Err(format!("invalid slide image name {name:?}"));
        }
        if out.contains_key(name) {
            continue;
        }
        let path = source.with_file_name(name);
        let mut read = || -> Result<Raster, String> {
            let metadata = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
            if !metadata.is_file() {
                return Err("expected a regular file beside the manuscript".into());
            }
            if let Ok(target) = output.canonicalize()
                && path.canonicalize().is_ok_and(|p| p == target)
            {
                return Err("refusing to overwrite slide image".into());
            }
            let limit = budget.limit();
            if metadata.len() > limit as u64 {
                return Err("image byte limit exceeded".into());
            }
            let mut bytes = Vec::new();
            fs::File::open(&path)
                .and_then(|file| file.take(limit as u64 + 1).read_to_end(&mut bytes))
                .map_err(|e| e.to_string())?;
            budget.decode(name, bytes)
        };
        let raster = read().map_err(|e| format!("slide image {}: {e}", path.display()))?;
        out.insert(name.to_owned(), raster);
    }
    Ok(out)
}
