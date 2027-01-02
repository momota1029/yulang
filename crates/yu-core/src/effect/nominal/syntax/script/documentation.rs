//! Keep lossless trees for the exact revisions checked by the module linker.
//! The ordinary check path neither collects nor retains these trees.
use super::super::{SourceFile, binders, modules, surface};
use super::{Diagnostic, Driver, K, Node, Prelude, TypeReport, Types, Warning};
use std::{collections::HashMap, path::Path, sync::Arc};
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

/// Results of one namespace check. Match methods by the defining file
/// and binding offset. The surface projection preserves source byte ranges,
/// even when the declaration loses its leading documentation nodes.
#[derive(Default)]
pub struct Standard {
    pub types: Types,
    methods: HashMap<(&'static str, u32), (String, String)>,
}

impl Standard {
    pub fn method<'a>(&'a self, file: &'a str, offset: u32, name: &str) -> Option<&'a str> {
        let (found, ty) = self.methods.get(&(file, offset))?;
        (found == name).then_some(ty)
    }

    pub(super) fn collect_methods(&mut self, d: &Driver<'_>) {
        for ((_, name), f) in d.methods.iter() {
            let Some(scheme) = f.inferred.get().and_then(|s| d.stored.public(s.clone())) else {
                continue;
            };
            let Some(binding) = f.body.ancestors().find(|n| n.kind() == K::BindingStatement) else {
                continue;
            };
            if !binding.first_token().is_some_and(|t| t.kind() == K::PubKw) {
                continue;
            }
            let root = binding.ancestors().last().unwrap();
            let file = d
                .link
                .and_then(|l| l.documentation_program(&root))
                .map(|m| m.file())
                .or_else(|| {
                    let (path, _) = d.bundled.loaded.iter().find(|(_, n)| **n == root)?;
                    Some(super::super::prelude::Module::values(path)?.1.file())
                });
            if let Some(file) = file {
                self.methods.insert(
                    (file, binding.text_range().start().into()),
                    (name.to_string(), scheme.to_string()),
                );
            }
        }
    }
}

impl Prelude {
    pub fn check_standard_documentation(&self, text: Arc<str>) -> Result<Standard, Diagnostic> {
        let surface = self.surface_at(text.clone(), None, None)?;
        let link = self.link_script(&surface, None, false, None, None)?;
        let mut report = Standard::default();
        self.check_linked(
            surface,
            &link,
            None,
            &text,
            Some(TypeReport::Standard(&mut report)),
        )?;
        Ok(report)
    }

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
        let mut types = Vec::new();
        let warnings = self.check_linked(
            surface,
            &link,
            Some(path),
            &text,
            Some(TypeReport::Public(&mut types)),
        )?;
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
