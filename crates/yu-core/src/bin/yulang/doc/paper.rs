use super::{Prelude, index::Entry};
use crate::pdf;
use std::path::Path;
use yu_core::effect::nominal::syntax::script::{PrintInputs, PrintJob, RunError, ScriptError};
use yu_syntax::SyntaxKind as K;

// Keep comment text and code inert. A PDF description uses a single
// paragraph, without the source delimiters for emphasis or code fences.
fn description(entry: &Entry) -> String {
    let mut text = String::new();
    for doc in &entry.documents {
        for token in doc.descendants_with_tokens().filter_map(|e| e.into_token()) {
            match token.kind() {
                K::YmStrongMarker
                | K::YmEmphasisMarker
                | K::YmCodeDelimiter
                | K::YmHeadingMarker
                | K::YmFenceMarker
                | K::YmQuoteFenceMarker => continue,
                _ if token
                    .parent()
                    .is_some_and(|n| n.kind() == K::YmCodeFenceInfo) =>
                {
                    continue;
                }
                _ => text.push_str(token.text()),
            }
        }
        text.push(' ');
    }
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

pub(super) fn render(
    lib: &Prelude,
    entries: &[Entry],
    standard: bool,
    path: &Path,
) -> Result<(), String> {
    let template = include_str!("paper.yu");
    let destination = path
        .to_str()
        .ok_or("expected a UTF-8 output path")?
        .to_owned();
    let mut fields = Vec::with_capacity(4 * entries.len());
    for entry in entries {
        fields.push(entry.title(standard));
        fields.push(entry.header.replace('\n', " "));
        fields.push(entry.ty.clone().unwrap_or_default());
        fields.push(description(entry));
    }
    lib.run_entry(template.into(), None, true, |script, strings| {
        let abort = |e: String| RunError::Abort(e.into());
        let renderer = pdf::Renderer::load(
            strings.ok_or_else(|| abort("missing document renderer".into()))?,
            template,
        )
        .map_err(abort)?;
        let mut documents = Vec::new();
        let job = PrintJob {
            destination: &destination,
            options: Ok(&renderer.options),
            documents: &mut documents,
        };
        let (roots, boxes) = script.run_with_print_inputs(
            &mut std::io::sink(),
            131_072,
            &fields,
            |name| Err(format!("unexpected document resource {name}")),
            PrintInputs::Documents(job, &renderer.metrics),
        )?;
        if documents.len() != 1 || documents[0].0 != destination {
            return Err(abort("expected one API reference".into()));
        }
        pdf::publish(
            Ok(renderer),
            Path::new("paper.yu"),
            template,
            script.render_sources(),
            boxes,
            documents,
            Some(&destination),
        )
        .map_err(abort)?;
        Ok(roots)
    })
    .map_err(|e| match e {
        ScriptError::Runtime(e) | ScriptError::Both(e, _) => crate::runtime_error(e),
        ScriptError::Compile(e) | ScriptError::AfterRun(e) => {
            format!("documentation template: {} {:?}", e.summary(), e.range)
        }
    })?;
    Ok(())
}
