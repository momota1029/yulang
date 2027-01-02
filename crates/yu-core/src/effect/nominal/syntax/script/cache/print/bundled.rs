//! Closed, standard article writers for the native distribution. A record
//! contains a checked program with replaceable inputs, never a rendered page.
use super::{Capture, Inputs, Prelude, Script, Window, decode};
use crate::effect::nominal::syntax::{
    K,
    script::{Entry, Reuse, STANDARD_HEADERS, host},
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
        // Only a closed writer may be selected before linking the entry.
        // Its imports and all their transitive dependencies belong to this build.
        let linked = link.as_ref()?;
        if !linked.sources.is_empty() || !linked.searches.is_empty() {
            return None;
        }
        let (_, mut inputs) = Inputs::printable(&surface, text, linked)?;
        let capture = Capture::default();
        let entry = Entry::new(None, Some(text));
        let root = surface.root.green().into_owned();
        let compiled = self
            .compile_body(
                surface,
                &link,
                &entry,
                false,
                None,
                None,
                Some(Reuse::Print(&capture, Some(&mut inputs))),
            )
            .ok()??;
        // Header spacing can change line numbers. Only the fixed libraries
        // may contribute pre-rendered host diagnostics to a bundled writer.
        if !entry.warnings.take().is_empty()
            || compiled
                .host_sites
                .values()
                .any(|site| !matches!(site, host::Location::Syntax { tree, .. } if tree != &root))
        {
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
    source: &str,
    draft: &mut Option<Box<Inputs>>,
) -> Option<Script> {
    if STANDARD_HEADERS.is_empty() {
        return None;
    }
    let doc = surface.root.last_child_or_token()?;
    if doc.kind() != K::Manuscript {
        return None;
    }
    let prefix = source.get(..usize::from(doc.text_range().start()))?;
    let mut current = None;
    let mut rest = STANDARD_HEADERS;
    while !rest.is_empty() {
        let ((key, data), next) = postcard::take_from_bytes::<(&[u8], &[u8])>(rest).ok()?;
        rest = next;
        if !key.is_empty() {
            continue;
        }
        let (text, code): (&str, &[u8]) = postcard::from_bytes(data).ok()?;
        // A cheap rejection only. Compare the actual syntax below, including
        // whitespace within each statement and the complete manuscript plan.
        let mut words = text.split_ascii_whitespace();
        if !prefix
            .split_ascii_whitespace()
            .all(|w| words.next() == Some(w))
            || words.next() != Some("...")
        {
            continue;
        }
        let (window, program) = postcard::take_from_bytes::<Option<Window>>(code).ok()?;
        let window = window?;
        if current.is_none() {
            current = Some(Inputs::article(surface, source, window.paper)?);
        }
        let (plan, inputs) = current.as_ref()?;
        if !window.accepts(inputs) {
            continue;
        }
        let before = lib.surface_for_lock(Arc::from(text), None, None).ok()?;
        if !Inputs::local_projection(&before, surface) {
            continue;
        }
        let (expected, _) = Inputs::article(&before, text, window.paper)?;
        if plan == &expected {
            return window.bind(decode(program)?, inputs);
        }
    }
    // A custom body under a standard header may still need an ordinary
    // compilation. Keep its input columns for that attempt only.
    *draft = current.map(|(_, inputs)| Box::new(inputs));
    None
}
