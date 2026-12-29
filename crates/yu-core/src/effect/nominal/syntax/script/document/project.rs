//! Reuse the previous resolution only for a closed, unchanged file set.
//! For each mount, the same prefix and embed requests imply the same
//! children in the same order. Compare the rest of the document with
//! the usual key before changing any executable inputs.
use super::super::super::SourceFile;
use super::*;
use std::collections::HashSet;

pub(super) struct Project {
    paths: HashSet<PathBuf>,
    entry: Imports,
    children: Vec<Imports>,
}

#[derive(PartialEq)]
struct Imports {
    flags: Flags,
    embeds: Vec<rowan::GreenNode>,
    labels: Vec<rowan::GreenNode>,
}

impl Imports {
    fn read(s: &Surface) -> Option<Self> {
        let embeds = s
            .sites
            .embeds
            .iter()
            .map(|&offset| {
                let t = s.root.token_at_offset(offset).right_biased()?;
                let site = t.parent_ancestors().find(|n| n.kind() == K::YmInlineRef)?;
                Some(site.green().into_owned())
            })
            .collect::<Option<_>>()?;
        let labels = s
            .sites
            .declarations(&s.root)
            .map(|n| n.green().into_owned())
            .collect();
        Some(Self {
            flags: Key::flags(s),
            embeds,
            labels,
        })
    }
}

impl Project {
    pub(super) fn remember(
        sources: &modules::Sources,
        entry: &Surface,
        parsed: &modules::ParsedFiles,
    ) -> Option<Self> {
        Some(Self {
            paths: sources.keys().cloned().collect(),
            entry: Imports::read(entry)?,
            children: parsed
                .surfaces()
                .map(Imports::read)
                .collect::<Option<_>>()?,
        })
    }

    pub(super) fn rebind(
        &self,
        old: &mut Compiled,
        lib: &Prelude,
        sources: &modules::Sources,
        entry: &Surface,
        text: &str,
        parsed: &mut modules::ParsedFiles,
        literal: &mut impl FnMut(&str),
    ) -> Option<()> {
        let key = old.key.as_ref()?;
        let deps = key.dependencies.as_ref()?;
        if self.paths.len() != sources.len()
            || !self.paths.iter().all(|p| sources.contains_key(p))
            || self.children.len() != deps.files.len()
            || self.entry != Imports::read(entry)?
        {
            return None;
        }
        let mut inputs = Inputs::default();
        if key.entry != FilePlan::read(&entry.root, text, 0, &mut inputs)? {
            return None;
        }
        let mut files = Vec::with_capacity(deps.files.len());
        for (i, (path, plan)) in deps.files.iter().enumerate() {
            let source = sources.get(path)?;
            let file = SourceFile(Arc::new((path.clone(), source.clone())));
            // A miss, including a parse error, always goes back through the
            // loader so it can report errors in the original traversal order.
            let current = parsed
                .read(i, &file, || {
                    lib.surface_at(source.clone(), Some(path), Some(sources))
                })
                .ok()?;
            if self.children[i] != Imports::read(&current)?
                || *plan != FilePlan::read(&current.root, source, i + 1, &mut inputs)?
            {
                return None;
            }
            files.push(file);
        }
        if inputs.params.scalars.len() != inputs.values.len() || !old.rebind(&inputs) {
            return None;
        }
        old.script.render_sources = files;
        render::file_literals(&entry.root, literal);
        for surface in parsed.surfaces() {
            render::file_literals(&surface.root, literal);
        }
        Some(())
    }
}

#[test]
fn unchanged_file_set_does_not_pin_an_old_embed_target() {
    let mut session = ManuscriptSession::new(Path::new("main.yu"), "html", "site");
    let mut files = modules::Sources::new();
    for (name, text) in [("a.yu", "甲"), ("b.yu", "乙")] {
        files.insert(
            name.into(),
            format!("emit (manuscript::get())\n...\n{text}").into(),
        );
    }
    for (module, expected) in [("a", "甲"), ("b", "乙"), ("a", "甲")] {
        let root = format!(
            "use std::yumark::format::*\nuse std::yumark::html::*\n\
            say ((html {{tag:0,}}).render (manuscript::get()))\n...\n\\embed mod {module}"
        );
        let (script, reused) = session
            .compile_with_sources(root.into(), &files, |_| {})
            .unwrap();
        assert!(!reused);
        let mut bytes = Vec::new();
        script.run(&mut bytes, 256).unwrap();
        assert!(String::from_utf8(bytes).unwrap().contains(expected));
        assert!(session.project.is_some());
    }
}
