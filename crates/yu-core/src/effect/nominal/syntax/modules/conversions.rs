//! §6.5. A conversion has no name of its own. A module sees the ones it
//! declares, those that the modules around it see, and the public ones of
//! a module it opens with `*`.
use super::*;

/// A `*` import of a module of this program.
pub(super) struct Import {
    pub owner: usize,
    pub from: usize,
    /// None for lexical use, false for our use, true for pub use.
    pub again: Option<bool>,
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
        let mut public = vec![std::collections::BTreeMap::new(); self.scopes.len()];
        for (i, item) in self.items.iter().enumerate() {
            if item.kind() == K::CastDeclaration {
                own[self.owners[i]].push((i, None));
                if let Some(wide) = reexports::visibility(item) {
                    public[self.owners[i]].insert(i, wide);
                }
            }
        }
        // Imports can form a cycle, so follow them until nothing is new.
        loop {
            let mut changed = false;
            for import in &self.cast_imports {
                let Some(wide) = import.again else {
                    continue;
                };
                let external = self.crosses_band(import.from, import.owner);
                for (i, visible) in public[import.from].clone() {
                    if external && !visible {
                        continue;
                    }
                    let target = &mut public[import.owner];
                    if target.get(&i).is_none_or(|old| wide && !*old) {
                        target.insert(i, wide);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for import in &self.cast_imports {
            let external = self.crosses_band(import.from, import.owner);
            let found = public[import.from]
                .iter()
                .filter(|&(_, wide)| !external || *wide);
            own[import.owner].extend(found.map(|(&i, _)| (i, Some(import.site.clone()))));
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
