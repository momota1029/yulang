//! Native renderer shared with the command-line and browser entry points.
//! Keep the private scene representation and its parsers together.
mod bibliography;
mod canvas;
mod export;
pub(super) mod fonts;
mod latex;
mod measure;
mod origins;
mod outline;
mod painter;
mod panels;
mod print;
mod proof;
#[cfg(not(target_family = "wasm"))]
mod raster;
#[allow(dead_code)]
mod scene;
mod spelling;
mod texts;

pub use canvas::{Item, Vector};
pub(super) use export::latex as export_latex;
pub use origins::{Entry, PanelSource};
pub use proof::{Frame, PlacedArea, Problem, SlideInfo, TextArea};
pub(super) use proof::{Preview, Proof};
pub use spelling::Reveal;

/// Decode a sibling image supplied by the editor. No paths are opened.
#[cfg(not(target_family = "wasm"))]
fn editor_figure(name: &str, data: Vec<u8>) -> Result<raster::Raster, String> {
    if !scene::valid_image_name(name) {
        return Err("expected a sibling PNG, JPEG or one-page PDF filename".into());
    }
    raster::Budget::default().decode(name, data)
}

/// Intrinsic aspect ratio for in-flow figures, before page breaking.
#[cfg(not(target_family = "wasm"))]
pub fn figure_size(name: &str, data: Vec<u8>) -> Result<(u32, u32), String> {
    Ok(editor_figure(name, data)?.size)
}

/// Render imported one-page PDFs to PNG. Retain validated PNG/JPEG bytes.
#[cfg(not(target_family = "wasm"))]
pub fn preview_figure(name: &str, data: Vec<u8>) -> Result<Vec<u8>, String> {
    let mut image = editor_figure(name, data)?;
    let settings = hayro::hayro_interpret::InterpreterSettings {
        font_resolver: std::sync::Arc::new(|_| None),
        render_annotations: false,
        ..Default::default()
    };
    image.rasterize_pdf(&settings, raster::TOTAL_PIXELS)?;
    Ok(image.data.as_ref().to_vec())
}

impl Preview {
    pub(super) fn checked_latex(
        &self,
        entry: &std::path::Path,
        files: &std::collections::HashMap<std::path::PathBuf, std::sync::Arc<str>>,
        proof: &Proof,
        labels: &[(String, String)],
        aliases: &[(String, String)],
    ) -> Result<String, Problem> {
        let script = self
            .compiler
            .last_compiled()
            .ok_or("missing manuscript program".to_owned())?;
        let lines = &proof.edition.pages.slide_lines;
        let tags: Vec<_> = proof
            .edition
            .scene
            .slide_tags
            .iter()
            .map(|(id, tag)| (tag.as_ref(), lines.get(id).map_or(&[][..], Vec::as_slice)))
            .collect();
        let sizes = &proof.edition.pages.display_sizes;
        let displays: Vec<_> = proof
            .edition
            .scene
            .display_sources
            .iter()
            .map(|(ids, source)| {
                let size = sizes.range(ids.clone()).map(|(_, s)| *s).reduce(f32::min);
                (source.as_ref(), size)
            })
            .collect();
        export::print(script, entry, files, &tags, &displays, labels, aliases)
    }
}

fn now() -> f64 {
    static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    START
        .get_or_init(std::time::Instant::now)
        .elapsed()
        .as_secs_f64()
        * 1000.
}
