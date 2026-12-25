//! §6.5. A conversion has no name of its own. A module sees the ones it
//! declares, those that the modules around it see, and the public ones of
//! a module it opens with `*`.
use super::*;

/// A `*` import of a module of this program.
pub(super) struct Import {
    pub owner: usize,
    pub from: usize,
    /// The import is itself public.
    pub again: bool,
    pub site: Node,
}

/// What one module adds to the conversions of the module around it.
pub(in super::super) struct Conversions {
    pub root: Node,
    pub parent: Option<usize>,
    /// Positions of the declarations, with the import that adds them.
    pub added: Vec<(usize, Option<Node>)>,
}

impl Link {
    /// The roots of the files that this program reads.
    pub(in super::super) fn program_files(&self) -> impl Iterator<Item = &Node> {
        self.program_roots.keys()
    }

    pub(in super::super) fn declares(&self, module: usize, position: usize) -> bool {
        self.owners[position] == module
    }

    /// One entry for each module, after the module around it.
    pub(in super::super) fn conversions(&self) -> Vec<Conversions> {
        let mut own = vec![Vec::new(); self.scopes.len()];
        let mut public = vec![std::collections::BTreeSet::new(); self.scopes.len()];
        for (i, item) in self.items.iter().enumerate() {
            if item.kind() == K::CastDeclaration {
                own[self.owners[i]].push((i, None));
                if reexports::visibility(item).is_some() {
                    public[self.owners[i]].insert(i);
                }
            }
        }
        // Imports can form a cycle, so follow them until nothing is new.
        loop {
            let mut changed = false;
            for import in self.cast_imports.iter().filter(|import| import.again) {
                for i in public[import.from].clone() {
                    changed |= public[import.owner].insert(i);
                }
            }
            if !changed {
                break;
            }
        }
        for import in &self.cast_imports {
            let found = public[import.from].iter();
            own[import.owner].extend(found.map(|&i| (i, Some(import.site.clone()))));
        }
        self.scopes
            .iter()
            .zip(own)
            .map(|(scope, added)| Conversions {
                root: scope.type_scope_root.clone().unwrap(),
                parent: scope.parent,
                added,
            })
            .collect()
    }
}
