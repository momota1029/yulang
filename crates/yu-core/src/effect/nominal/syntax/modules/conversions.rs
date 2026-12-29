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
        for (i, item) in self.items.all().iter().enumerate() {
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

/// Syntactic candidates for a later constraint on a weak construction.
/// The normal solver still resolves local binders and decides the type.
/// Each link owns exactly one immutable declaration stream.
pub(super) struct Readers {
    inputs: Vec<Vec<usize>>,
    readers: Vec<Vec<usize>>,
}

impl Readers {
    fn collect(link: &Link) -> Self {
        let slots = link.binding_slots();
        let mut inputs = vec![Vec::new(); link.items.len()];
        let mut readers = vec![Vec::new(); link.items.len()];
        for (pos, item) in link.items.all().iter().enumerate() {
            if !matches!(
                item.kind(),
                K::BindingStatement | K::OperatorChain | K::ForStatement | K::PostfixIfExpression
            ) {
                continue;
            }
            for site in item
                .descendants()
                .filter(|n| n.kind() == K::IdentifierExpression)
            {
                // A read and a reference to the same cell can both
                // determine the element of an earlier construction.
                if let Ok(name) = super::super::binders::spelling(&site)
                    && let Ok(Some(key)) =
                        link.value_key(Some(pos), &Local::key_name(name), &site, || false)
                    && let Some(&source) = slots.get(key)
                    && source != pos
                    && link.owners[pos] == link.owners[source]
                    && readers[source].last() != Some(&pos)
                {
                    readers[source].push(pos);
                    inputs[pos].push(source);
                }
            }
        }
        Self { inputs, readers }
    }

    fn subsequent(&self, initial: usize) -> Vec<usize> {
        // Invariant arguments can be shared by several inputs of a reader.
        // A later use of any such input may constrain the original one.
        // Close in both directions, stopping at already checked bindings.
        let mut selected = HashSet::new();
        let mut order: Vec<_> = self.readers[initial]
            .iter()
            .copied()
            .filter(|&i| i > initial && selected.insert(i))
            .collect();
        let mut cursor = 0;
        while cursor < order.len() {
            let current = order[cursor];
            cursor += 1;
            for &next in self.readers[current].iter().chain(&self.inputs[current]) {
                if next > initial && selected.insert(next) {
                    order.push(next);
                }
            }
        }
        order.sort_unstable();
        order
    }
}

impl Link {
    // §6.5. Only build the index when a construction needs later evidence.
    pub(in super::super) fn construction_users(&self, position: usize) -> Vec<(usize, &Node)> {
        let index = self
            .construction_uses
            .get_or_init(|| Box::new(self.without_test_reads(|| Readers::collect(self))));
        index
            .subsequent(position)
            .into_iter()
            .map(|i| (i, &self.items[i]))
            .collect()
    }
}
