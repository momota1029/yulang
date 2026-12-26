//! A chapter route shares the import grammar, namespace and file search.
//! Resolve it once per occurrence, independently of the chosen formats.
use super::*;

#[derive(Default)]
pub(super) struct Chapters {
    pending: Vec<(usize, Node, Vec<String>)>,
    targets: HashMap<Node, usize>,
    pub(super) children: bool,
}

enum Source {
    Child(String),
    Band(bands::Route),
}

impl Loader<'_> {
    pub(super) fn collect_chapters(
        &mut self,
        owner: usize,
        root: &Node,
        folder: Option<&Directories>,
        embeds: &[rowan::TextSize],
    ) -> Result<(), Diagnostic> {
        let mut files = Vec::new();
        for &start in embeds {
            let site = root
                .token_at_offset(start)
                .right_biased()
                .and_then(|t| t.parent_ancestors().find(|n| n.kind() == K::YmInlineRef))
                .ok_or_else(|| unsupported(root))?;
            let tree = one(&site, K::UseTree)?;
            let mut request = imports::Request::parse(&site)?;
            if request.end.is_some() {
                return Err(unsupported(&tree));
            }
            request
                .names
                .push(request.single.ok_or_else(|| unsupported(&tree))?);
            if let Some(route) = request.route {
                files.push((Source::Band(route), site.clone()));
            } else if tokens(&tree).any(|t| t.kind() == K::ModKw) {
                files.push((Source::Child(request.names[0].clone()), site.clone()));
            }
            self.link
                .chapters
                .pending
                .push((owner, site, request.names));
        }
        // Initializers from the preamble precede chapter initializers.
        // A chapter named std still shadows the bundled namespace.
        if self.link.scopes[owner].parent.is_none()
            && !files
                .iter()
                .any(|(source, _)| matches!(source, Source::Child(name) if name == "std"))
        {
            self.load_programs(root)?;
        }
        for (source, site) in files {
            match source {
                Source::Band(route) => {
                    let target = self.band(owner, route, &site)?;
                    self.link.band_targets.insert(site, target);
                }
                Source::Child(name) if !self.link.scopes[owner].children.contains_key(&name) => {
                    let child = self.file(owner, folder, &name, &site)?;
                    self.mount(owner, name, child, &site)?;
                }
                Source::Child(_) => (),
            }
        }
        Ok(())
    }
}

impl Link {
    pub(super) fn resolve_chapters(&mut self) -> Result<(), Diagnostic> {
        for (owner, site, path) in std::mem::take(&mut self.chapters.pending) {
            let module = match self.band_targets.get(&site) {
                Some(&root) => self.band_namespace(owner, root, &path, &site),
                None => self.namespace(self.import_start(owner, &site), &path, &site),
            }
            .map_err(|e| self.locate(&site, e))?;
            let position = self.scopes[module].manuscript.ok_or_else(|| {
                self.locate(&site, error(&site, Cause::Unknown("manuscript".into())))
            })?;
            self.chapters.targets.insert(site, position);
        }
        Ok(())
    }

    pub fn has_chapters(&self) -> bool {
        self.chapters.children
    }

    pub fn chapter(&self, site: &Node) -> Option<usize> {
        self.chapters.targets.get(site).copied()
    }

    pub fn manuscript(&self, position: Option<usize>) -> Option<usize> {
        if self.flat {
            return self
                .items
                .last()
                .filter(|n| n.kind() == K::Manuscript)
                .map(|_| self.items.len() - 1);
        }
        let mut scope = position.map_or(0, |i| self.owners[i]);
        loop {
            let frame = &self.scopes[scope];
            if let Some(i) = frame.manuscript {
                return Some(i);
            }
            scope = frame.parent?;
        }
    }

    pub fn document(&self, position: usize) -> &Node {
        &self.items[position]
    }

    // Only a direct top-level call in the sending file can be collected
    // statically. A conditional request would require a runtime handler.
    pub fn chapter_send(&self, position: usize, site: &Node, doc: usize) -> bool {
        let owner = self.owners[position];
        let item = &self.items[position];
        owner != 0
            && self.scopes[owner].manuscript == Some(doc)
            && item.kind() == K::OperatorChain
            && (site == item || site.parent().as_ref() == Some(item))
    }
}
