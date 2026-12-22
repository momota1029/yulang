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

impl Preview {
    pub(super) fn checked_latex(
        &self,
        entry: &std::path::Path,
        files: &std::collections::HashMap<std::path::PathBuf, std::sync::Arc<str>>,
    ) -> Result<String, Problem> {
        let script = self
            .compiler
            .last_compiled()
            .ok_or("missing manuscript program".to_owned())?;
        export::print(script, entry, files)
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
