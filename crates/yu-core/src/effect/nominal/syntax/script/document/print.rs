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

// A bundled writer has no external inputs. Compare the actual trees of its
// imports and writer call, allowing spacing only between complete statements.
// The variable tail keeps the ordinary shape, feature and source-site checks.
#[derive(PartialEq)]
pub(in super::super) struct Article {
    header: Vec<rowan::GreenNode>,
    steps: Vec<Shape>,
    flags: Flags,
}

impl Inputs {
    pub(in super::super) fn article(
        surface: &Surface,
        text: &str,
        paper: bool,
    ) -> Option<(Article, Self)> {
        let root = surface.root.green();
        let mut children = root.children();
        if children.next_back()?.kind() != K::Manuscript.into() {
            return None;
        }
        let mut header = Vec::new();
        for child in children {
            match child {
                rowan::NodeOrToken::Node(n) => header.push(n.to_owned()),
                rowan::NodeOrToken::Token(t)
                    if t.kind() == K::Whitespace.into() || t.kind() == K::Newline.into() => {}
                _ => return None,
            }
        }
        let (plan, inputs) = Self::local_plan(surface, text, paper)?;
        let Key {
            entry: FilePlan { steps, prefix: _ },
            flags,
            dependencies: None,
        } = plan.0
        else {
            return None;
        };
        Some((
            Article {
                header,
                steps,
                flags,
            },
            inputs,
        ))
    }

    pub(in super::super) fn for_capture(
        surface: &Surface,
        text: &str,
        link: &modules::Link,
        draft: Option<Box<Self>>,
    ) -> Option<Self> {
        // With no child documents, Key::extract only adds dependency
        // metadata after reading the entry. The columns depend on paper.
        if let Some(inputs) = draft
            && link.sources.is_empty()
            && link.uses_typeset()
            && !link.uses_band_routes()
            && link.math == inputs.prose.paper
        {
            return Some(*inputs);
        }
        Self::printable(surface, text, link).map(|(_, inputs)| inputs)
    }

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
