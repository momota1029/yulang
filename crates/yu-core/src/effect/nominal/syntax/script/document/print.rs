//! An edited entry must supply the same document key as the checked
//! revision. Reconstruct both keys with the ordinary parser. Never
//! persist syntax trees or depend on the address of a syntax node.
use super::*;

#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
pub(in super::super) struct Window {
    first: usize,
    prose_pc: usize,
    texts: usize,
    columns: usize,
    pub(in super::super) paper: bool,
}

#[derive(PartialEq)]
pub(in super::super) struct Plan(Key);

impl Plan {
    pub(in super::super) fn prefix(&self) -> &str {
        &self.0.entry.prefix
    }
}

impl Inputs {
    pub(in super::super) fn printable(
        surface: &Surface,
        text: &str,
        link: &modules::Link,
    ) -> Option<(Plan, Self)> {
        if !link.uses_typeset() || link.uses_band_routes() {
            return None;
        }
        let mut inputs = Self::default();
        inputs.prose.paper = link.math && link.sources.is_empty();
        let key = Key::extract(surface, text, Some(link), &mut inputs)?;
        Some((Plan(key), inputs))
    }

    // The archived window was made from a linked, printable document.
    // For an entry with no file searches, module inputs or band routes,
    // all imported programs belong to this build. An identical prefix
    // selects them again. Require identical projection decisions as well
    // as the editor's complete syntax key for the variable tail.
    pub(in super::super) fn local_projection(old: &Surface, new: &Surface) -> bool {
        let simple = |s: &surface::Sites| {
            s.embeds.is_empty()
                && s.anchors.is_empty()
                && !s.infixes.active()
                && !s.infixes.has_imports()
        };
        let (a, b) = (&old.sites, &new.sites);
        simple(a)
            && simple(b)
            && a.control_names == b.control_names
            && a.local_libraries == b.local_libraries
            && a.programs == b.programs
            && a.needs_site_checks == b.needs_site_checks
            && a.pattern_type_starts == b.pattern_type_starts
            && a.case_blocks == b.case_blocks
            && a.parser_actions == b.parser_actions
    }

    pub(in super::super) fn local_plan(
        surface: &Surface,
        text: &str,
        paper: bool,
    ) -> Option<(Plan, Self)> {
        let mut inputs = Self::default();
        inputs.prose.paper = paper;
        let key = Key::extract(surface, text, None, &mut inputs)?;
        Some((Plan(key), inputs))
    }

    pub(in super::super) fn window(&self) -> Window {
        Window {
            first: self.first,
            prose_pc: self.prose_pc,
            texts: self.values.len(),
            columns: self.prose.len(),
            paper: self.prose.paper,
        }
    }
}

impl Window {
    pub(in super::super) fn accepts(self, inputs: &Inputs) -> bool {
        self.paper == inputs.prose.paper
            && self.texts == inputs.values.len()
            && self.columns == inputs.prose.len()
    }

    pub(in super::super) fn bind(self, script: Script, inputs: &Inputs) -> Option<Script> {
        // Same restriction as ManuscriptSession. A label inside the
        // variable tail would still describe the previous revision.
        if !self.accepts(inputs)
            || script
                .host_sites
                .values()
                .any(host::Location::in_manuscript)
        {
            return None;
        }
        let mut compiled = Compiled {
            script,
            key: None,
            first: self.first,
            prose_pc: self.prose_pc,
        };
        compiled.rebind(inputs).then_some(compiled.script)
    }
}
