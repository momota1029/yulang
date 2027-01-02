//! Keep lossless trees for the exact revisions checked by the module linker.
//! The ordinary check path neither collects nor retains these trees.
use super::super::{SourceFile, binders, modules, surface};
use super::{Diagnostic, Node, Prelude, Types, Warning};
use std::{path::Path, sync::Arc};
use yu_syntax::documentation::{Declaration, declarations_with_patterns};

pub struct Documentation {
    pub files: Vec<File>,
    pub warnings: Vec<Warning>,
    pub types: Types,
}

pub struct File {
    source: SourceFile,
    root: Node,
    prefix: String,
    private: bool,
}

impl File {
    pub fn path(&self) -> &Path {
        &self.source
    }

    pub fn declarations(&self) -> Result<Vec<Declaration>, String> {
        let mut entries = declarations_with_patterns(
            &self.path().to_string_lossy(),
            &self.root,
            self.source.text(),
            self.private,
            |pattern| {
                binders::sites(pattern)
                    .ok()?
                    .iter()
                    .map(|site| binders::spelling(site).ok())
                    .collect()
            },
        )?;
        for entry in &mut entries {
            entry.module.insert_str(0, &self.prefix);
        }
        Ok(entries)
    }
}

impl Prelude {
    pub fn check_documentation(
        &self,
        path: &Path,
        text: Arc<str>,
        private: bool,
    ) -> Result<Documentation, Diagnostic> {
        let prepared = self.script_syntax(text.clone(), Some(path), None, |_| {})?;
        let root = Node::new_root(prepared.0.green().clone());
        let surface = Self::prepared_surface(prepared)?;
        let mut children = Children::default();
        let link = self.link_script(&surface, Some(path), false, None, Some(&mut children))?;
        let (warnings, types) = self.check_linked(surface, &link, Some(path), &text, true)?;
        let mut files = vec![File {
            source: SourceFile(Arc::new((path.to_owned(), text))),
            root,
            prefix: String::new(),
            private,
        }];
        if let Some(link) = link {
            for (projected, root, source) in children.0 {
                if let Some(prefix) = link.documentation_prefix(&projected, private) {
                    files.push(File {
                        source,
                        root,
                        prefix,
                        private,
                    });
                }
            }
        }
        Ok(Documentation {
            files,
            warnings,
            types,
        })
    }
}

#[derive(Default)]
struct Children(Vec<(Node, Node, SourceFile)>);

impl modules::ChildParser for Children {
    fn child(
        &mut self,
        lib: &Prelude,
        _: usize,
        file: &SourceFile,
        sources: Option<&modules::Sources>,
        input: modules::infix::ChildInput<'_, '_>,
    ) -> Result<surface::Surface, Diagnostic> {
        let prepared = input.parse(lib, file, sources, |_| {})?;
        let root = Node::new_root(prepared.0.green().clone());
        let surface = Prelude::prepared_surface(prepared)?;
        self.0.push((surface.root.clone(), root, file.clone()));
        Ok(surface)
    }
}
