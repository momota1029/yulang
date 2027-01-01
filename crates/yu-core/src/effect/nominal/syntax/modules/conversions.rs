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
    slots: HashMap<String, usize>,
    index: std::cell::RefCell<Index>,
}

struct Index {
    pending: Vec<Vec<usize>>,
    inputs: Vec<Vec<usize>>,
    readers: Vec<Vec<usize>>,
}

impl Readers {
    fn new(link: &Link) -> Self {
        // Group positions without opening any syntax cursors. A later
        // query for an earlier binding can extend the same suffix.
        let mut pending = vec![Vec::new(); link.scopes.len()];
        for (pos, &owner) in link.owners.iter().enumerate() {
            if matches!(
                link.items.kind(pos),
                K::BindingStatement | K::OperatorChain | K::ForStatement | K::PostfixIfExpression
            ) {
                pending[owner].push(pos);
            }
        }
        Self {
            slots: link.binding_slots(),
            index: std::cell::RefCell::new(Index {
                pending,
                inputs: vec![Vec::new(); link.items.len()],
                readers: vec![Vec::new(); link.items.len()],
            }),
        }
    }

    // ConstructionReaders.subsequent_iff. Every edge stays inside one
    // owner. The first step goes to a later reader. Both endpoints of
    // every subsequent step are later, even along a reversed edge.
    fn subsequent(&self, link: &Link, initial: usize) -> Vec<usize> {
        let owner = link.owners[initial];
        let mut index = self.index.borrow_mut();
        while let Some(pos) = index.pending[owner].pop_if(|&mut p| p > initial) {
            for site in link.items[pos]
                .descendants()
                .filter(|n| n.kind() == K::IdentifierExpression)
            {
                // A read and a reference to the same cell can both
                // determine the element of an earlier construction.
                if let Ok(name) = super::super::binders::spelling(&site)
                    && let Ok(Some(key)) =
                        link.value_key(Some(pos), &Local::key_name(name), &site, || false)
                    && let Some(&source) = self.slots.get(key)
                    && source != pos
                    && owner == link.owners[source]
                    && index.readers[source].last() != Some(&pos)
                {
                    index.readers[source].push(pos);
                    index.inputs[pos].push(source);
                }
            }
        }
        index.subsequent(initial)
    }
}

impl Index {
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
        if position + 1 == self.items.len() {
            return Vec::new();
        }
        self.without_test_reads(|| {
            self.construction_uses
                .get_or_init(|| Box::new(Readers::new(self)))
                .subsequent(self, position)
        })
        .into_iter()
        .map(|i| (i, &self.items[i]))
        .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn later_readers_extend_backwards_inside_one_module() {
        let lib = Prelude::standard().unwrap();
        let surface = lib.surface(
            "my a = [1]\nmy b = [2]\nmy pair = (a,b,a)\nmy next = b\nmod inner:\n    my xs = a\n    my ys = xs\nmy result = pair".into(),
        ).unwrap();
        let mut link = Link::collect(
            &lib,
            &surface.root,
            None,
            false,
            &surface.sites,
            None,
            None,
            #[cfg(not(target_family = "wasm"))]
            None,
        )
        .unwrap();
        let pos = |name: &str| {
            link.items
                .all()
                .iter()
                .position(|n| n.text().to_string().starts_with(&format!("my {name} =")))
                .unwrap()
        };
        let [a, b, pair, next, xs, ys, result] =
            ["a", "b", "pair", "next", "xs", "ys", "result"].map(pos);
        link.trace_tests();
        let users = |p| {
            link.construction_users(p)
                .into_iter()
                .map(|(i, _)| i)
                .collect::<Vec<_>>()
        };
        assert_eq!(users(pair), [result]);
        let pending = |p: usize| {
            link.construction_uses.get().unwrap().index.borrow().pending[link.owners[p]].clone()
        };
        assert!(pending(xs).contains(&ys));
        assert!(pending(a).contains(&pair));
        // A read of a also reaches b through the shared pair. Starting
        // at b excludes both earlier declarations even after the scan.
        assert_eq!(users(a), [b, pair, next, result]);
        assert_eq!(users(b), [pair, next, result]);
        assert!(pending(xs).contains(&ys));
        assert_eq!(users(xs), [ys]);
        assert_eq!(users(a), [b, pair, next, result]);
        assert!(link.test_edges().iter().all(Vec::is_empty));
    }
}
