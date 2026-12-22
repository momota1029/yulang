//! PowerPoint needs a bitmap for an imported PDF. Render the page once
//! per source attachment. Body text, equations and shapes stay editable.
use super::super::raster::{TOTAL_BYTES, TOTAL_PIXELS};
use super::{Data, Error, Images};
use hayro::{RenderCache, RenderSettings, hayro_interpret::InterpreterSettings};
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
        if let Some(pdf) = image.vector.take() {
            let page = &pdf.pages()[0];
            let (w, h) = page.render_dimensions();
            let scale = 3.0f32
                .min(2048. / w.max(h))
                .min(((share.min(2_250_000) as f32) / (w * h)).sqrt());
            let width = (w * scale).max(1.) as u16;
            let height = (h * scale).max(1.) as u16;
            if u64::from(width) * u64::from(height) > share {
                return Err(Error::Furniture(
                    "PowerPoint image pixel limit exceeded".into(),
                ));
            }
            let pixmap = hayro::render(
                page,
                &RenderCache::new(),
                &settings,
                &RenderSettings {
                    x_scale: f32::from(width) / w,
                    y_scale: f32::from(height) / h,
                    width: Some(width),
                    height: Some(height),
                    ..Default::default()
                },
            );
            image.extension = "png";
            image.data = pixmap
                .into_png()
                .map_err(|e| Error::Furniture(format!("PowerPoint figure: {e}")))?
                .into();
            // Use the unrounded aspect ratio from the original PDF in fit_image.
        }
        remaining = remaining
            .checked_sub(image.data.as_ref().len())
            .ok_or_else(|| Error::Furniture("PowerPoint image byte limit exceeded".into()))?;
    }
    Ok(())
}
