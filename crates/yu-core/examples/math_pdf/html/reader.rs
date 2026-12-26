//! A single checked manuscript over a named, in-memory set of resources.
//! Reader edits replace input data, never source code or resource names.
//! The host supplies the same --html argument as normal publication.
use super::super::bibliography;
use super::svg::{Formula, paper::Palette};
use serde::{Deserialize, Serialize};
use std::{path::Path, sync::Arc};
use yu_core::effect::nominal::syntax::script::{Host, ManuscriptSession, RunError, Script};

#[derive(Serialize, Deserialize)]
struct Seed {
    source: Arc<str>,
    inputs: Vec<(String, Arc<str>)>,
    strip: bool,
    palette: Option<Palette>,
}

struct Program {
    source: Arc<str>,
    script: Script,
    names: Vec<String>,
}

impl Program {
    fn check(
        source: Arc<str>,
        inputs: Vec<(String, Arc<str>)>,
    ) -> Result<(Self, Vec<Arc<str>>), String> {
        let (names, values): (Vec<_>, Vec<_>) = inputs.into_iter().unzip();
        let mut unique = std::collections::HashSet::new();
        if names.is_empty()
            || !names
                .iter()
                .all(|name| !name.is_empty() && unique.insert(name))
        {
            return Err("Expected distinct input names.".into());
        }
        let script = ManuscriptSession::new(Path::new("article.yu"), "paper", "site")
            .compile_immutable(source.clone(), &Default::default())
            .map_err(|e| format!("article.yu:{:?}: {:?}", e.range, e.cause))?;
        Ok((
            Self {
                source,
                script,
                names,
            },
            values,
        ))
    }

    fn render(
        &self,
        values: &[Arc<str>],
        initial: bool,
        images: impl FnOnce(&[Formula<'_>]) -> Result<Vec<String>, String>,
    ) -> Result<String, String> {
        if values.len() != self.names.len() {
            return Err("Expected a complete input vector.".into());
        }
        let mut commands = Vec::new();
        let mut read = vec![false; self.names.len()];
        self.script
            .run_with_resources(
                &mut commands,
                65536,
                Host::Preview,
                &["--html".to_owned()],
                |name| {
                    let i = self
                        .names
                        .iter()
                        .position(|key| key == name)
                        .ok_or_else(|| {
                            format!("No input named {name:?}. Add --input for this resource.")
                        })?;
                    read[i] = true;
                    Ok(values[i].clone())
                },
            )
            .map_err(|error| match error {
                RunError::Abort(reason) => reason.to_string(),
                other => format!("run: {other:?}"),
            })?;
        if initial && let Some(i) = read.iter().position(|v| !*v) {
            return Err(format!(
                "The initial paper did not read input {:?}.",
                self.names[i]
            ));
        }
        let commands = String::from_utf8(commands).map_err(|e| e.to_string())?;
        let resolved = bibliography::resolve(commands, &mut ()).map_err(|e| e.message)?;
        super::with_images(
            &resolved,
            &self.source,
            Path::new("article.yu"),
            self.script.render_sources(),
            None,
            |cells| Ok(images(cells)?.into_iter().map(Some).collect()),
        )
    }
}

/// Internal publication protocol. The publisher creates the private
/// directory and gives us the initial values and the one entry file.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn publish(source: &Path, request: &Path, output: &Path) -> Result<(), String> {
    use std::fs;
    let source: Arc<str> = fs::read_to_string(source)
        .map_err(|e| e.to_string())?
        .into();
    let (strip, inputs) = serde_json::from_slice(&fs::read(request).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    let (program, values) = Program::check(source.clone(), inputs)?;
    let mut palette = None;
    let html = program.render(&values, true, |cells| {
        if cells.is_empty() {
            return Ok(Vec::new());
        }
        let (prepared, images) = super::svg::paper::prepare(cells)?;
        palette = Some(prepared);
        Ok(images)
    })?;
    let seed = Seed {
        source,
        inputs: program.names.into_iter().zip(values).collect(),
        strip,
        palette,
    };
    let bytes = serde_json::to_vec(&seed).map_err(|e| e.to_string())?;
    fs::write(output.with_extension("json"), bytes).map_err(|e| e.to_string())?;
    fs::write(output, html).map_err(|e| e.to_string())
}

#[cfg(any(test, target_arch = "wasm32"))]
mod session;
#[cfg(any(test, target_arch = "wasm32"))]
pub(crate) use session::Reader;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests;
