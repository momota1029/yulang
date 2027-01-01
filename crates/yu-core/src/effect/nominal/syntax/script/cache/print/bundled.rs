//! Closed, standard article writers for the native distribution. A record
//! contains a checked program with replaceable inputs, never a rendered page.
use super::{Capture, Inputs, Prelude, Script, Window, decode};
use crate::effect::nominal::syntax::{
    modules::Link,
    script::{Entry, Reuse, STANDARD_HEADERS, document::print::Plan},
    surface::Surface,
};
use std::sync::Arc;

const FORMATS: [&str; 2] = ["article", "ams"];
const BODIES: [&str; 3] = [
    "First.\n\nSecond.",
    "# Section\n\nParagraph.",
    "\\title: Title\n\\author: Author\n\\abstract: Abstract.\n\n# Section\n\nParagraph.",
];

fn source(format: &str, body: &str) -> Arc<str> {
    format!(
        "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::{format}::*\n\
         write_article manuscript::get()\n\n...\n\n{body}\n"
    )
    .into()
}

impl Prelude {
    pub(in crate::effect::nominal::syntax::script) fn append_standard_prints(
        &self,
        bytes: &mut Vec<u8>,
    ) -> Result<(), String> {
        let mut lib = self.clone();
        lib.render_site = Some(("paper", "site"));
        for format in FORMATS {
            for (i, body) in BODIES.iter().enumerate() {
                let text = source(format, body);
                let code = lib
                    .prepare_print(&text)
                    .ok_or_else(|| format!("cannot prepare {format} article layout {i}"))?;
                // The header reader skips keys it does not recognize.
                // A serialized header Key is never empty.
                let record = postcard::to_stdvec(&(text.as_ref(), code.as_slice()))
                    .map_err(|e| e.to_string())?;
                eprintln!("standard print {format} {i} {} bytes", record.len());
                postcard::to_io(&(&[] as &[u8], record), &mut *bytes).map_err(|e| e.to_string())?;
            }
        }
        Ok(())
    }

    fn prepare_print(&self, text: &Arc<str>) -> Option<Vec<u8>> {
        let surface = self.surface_for_lock(text.clone(), None, None).ok()?;
        let link = self
            .link_with_lock(&surface, None, false, None, None, None)
            .ok()?;
        let (_, mut inputs) = Inputs::printable(&surface, text, link.as_ref()?)?;
        let capture = Capture::default();
        let entry = Entry::new(None, Some(text));
        self.compile_body(
            surface,
            &link,
            &entry,
            false,
            None,
            None,
            Some(Reuse::Print(&capture, Some(&mut inputs))),
        )
        .ok()??;
        if !entry.warnings.take().is_empty() {
            return None;
        }
        let bytes = capture.0.into_inner()?.0;
        // Fail the build if a writer stopped accepting dynamic inputs.
        bind(&bytes, &inputs)?;
        Some(bytes)
    }
}

fn bind(code: &[u8], inputs: &Inputs) -> Option<Script> {
    let (window, program): (Option<Window>, _) = postcard::take_from_bytes(code).ok()?;
    window?.bind(decode(program)?, inputs)
}

pub(in crate::effect::nominal::syntax::script) fn restore(
    lib: &Prelude,
    surface: &Surface,
    link: &Link,
    plan: &Plan,
    inputs: &Inputs,
) -> Option<Script> {
    if !link.sources.is_empty() || !link.searches.is_empty() {
        return None;
    }
    // The current document has already been parsed and linked. Only
    // compiler-owned examples are projected here, with no filesystem.
    let mut rest = STANDARD_HEADERS;
    while !rest.is_empty() {
        let ((key, data), next) = postcard::take_from_bytes::<(&[u8], &[u8])>(rest).ok()?;
        rest = next;
        if !key.is_empty() {
            continue;
        }
        let (text, code): (&str, &[u8]) = postcard::from_bytes(data).ok()?;
        if !text.starts_with(plan.prefix()) {
            continue;
        }
        // Reject an incompatible input count before parsing or linking
        // this example. A match still requires the full plan and bind.
        let (window, _) = postcard::take_from_bytes::<Option<Window>>(code).ok()?;
        if !window?.accepts(inputs) {
            continue;
        }
        let before = lib.surface_for_lock(Arc::from(text), None, None).ok()?;
        if !Inputs::local_projection(&before, surface) {
            continue;
        }
        let old = lib
            .link_with_lock(&before, None, false, None, None, None)
            .ok()??;
        let (expected, _) = Inputs::printable(&before, text, &old)?;
        if &expected == plan {
            return bind(code, inputs);
        }
    }
    None
}
