//! PowerPoint needs a bitmap for an imported PDF. Render the page once
//! per source attachment. Body text, equations and shapes stay editable.
use super::super::raster::{TOTAL_BYTES, TOTAL_PIXELS};
use super::{Data, Error, Images};
use hayro::hayro_interpret::InterpreterSettings;
use std::sync::Arc;

pub(super) fn prepare(images: &mut Images, fallback: Option<&Data>) -> Result<(), Error> {
    let pages = images.values().filter(|i| i.vector.is_some()).count();
    if pages == 0 {
        return Ok(());
    }
    let used: u64 = images
        .values()
        .filter(|i| i.vector.is_none())
        .map(|i| u64::from(i.size.0) * u64::from(i.size.1))
        .sum();
    let share = TOTAL_PIXELS.saturating_sub(used) / pages as u64;
    let fallback = fallback.cloned();
    let settings = InterpreterSettings {
        font_resolver: Arc::new(move |_| Some((Arc::new(fallback.clone()?), 0))),
        render_annotations: false,
        ..Default::default()
    };
    let mut remaining = TOTAL_BYTES;
    for image in images.values_mut() {
        image
            .rasterize_pdf(&settings, share)
            .map_err(|e| Error::Furniture(format!("PowerPoint {e}")))?;
        remaining = remaining
            .checked_sub(image.data.as_ref().len())
            .ok_or_else(|| Error::Furniture("PowerPoint image byte limit exceeded".into()))?;
    }
    Ok(())
}
