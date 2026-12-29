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
}

#[derive(PartialEq)]
pub(in super::super) struct Plan(Key);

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
        let key = Key::extract(surface, text, Some(link), &mut inputs)?;
        Some((Plan(key), inputs))
    }

    pub(in super::super) fn window(&self) -> Window {
        Window {
            first: self.first,
            prose_pc: self.prose_pc,
            texts: self.values.len(),
            columns: self.prose.len(),
        }
    }
}

impl Window {
    pub(in super::super) fn bind(self, script: Script, inputs: &Inputs) -> Option<Script> {
        // Same restriction as ManuscriptSession. A label inside the
        // variable tail would still describe the previous revision.
        if self.texts != inputs.values.len()
            || self.columns != inputs.prose.len()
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
