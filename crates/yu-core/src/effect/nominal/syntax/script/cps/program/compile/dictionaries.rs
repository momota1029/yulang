//! §6.1–3. Keep one code body and pass a vector of resolved entries
//! and numeric floors in its environment. A slot can be another already bound function.
//! No runtime type test or global coherence.
use super::super::super::Selection;
use super::*;
use rustc_hash::FxHashSet;

#[derive(Default)]
pub(super) struct Dictionaries {
    pub definitions: FxHashMap<Node, u32>,
    pub required: FxHashSet<u32>,
    bindings: FxHashMap<Node, Binding>,
    floors: FxHashMap<(Node, u32), (u32, u32)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Binding {
    Static(u32, Src),
    Slot(u32, u32),
}

impl Dictionaries {
    pub fn contains(&self, site: &Node) -> bool {
        self.bindings.contains_key(site)
    }

    fn bind(&mut self, site: &Node, entry: Binding) -> Check<()> {
        if *self.bindings.entry(site.clone()).or_insert(entry) != entry {
            return Err(unsupported(site));
        }
        Ok(())
    }
}

fn direct_head(facts: &Facts, owner: &Node, tail: &Node) -> Check<Node> {
    let mut head = tail.clone();
    while matches!(
        head.kind(),
        K::MlArgument | K::CallTail | K::ColonApplicationTail
    ) {
        head = head.prev_sibling().ok_or_else(|| unsupported(tail))?;
    }
    match head.kind() {
        K::IdentifierExpression => Ok(head),
        // A companion is applied first to its receiver. The checker
        // records the final argument as the call, the field as the read.
        K::FieldTail if matches!(facts.selections.get(&head), Some(Selection::Method(body)) if body == owner) => {
            Ok(head)
        }
        _ => Err(unsupported(tail)),
    }
}

// One checked invocation. A target may acquire its own environment
// when a nested prerequisite has been processed.
// An expression can contain more than one binary operation. The
// offset distinguishes their right operands within the same node.
type Row = FxHashMap<(Node, Option<u32>), Entry>;

#[derive(Clone, Copy)]
enum Entry {
    Function(u32, Src),
    Minimum(Base),
}

// One entry per lexical site in one invocation. A later visit can
// supply its bound environment, never replace it by a different one.
fn record(row: &mut Row, site: &Node, id: u32, source: Src) -> Check<()> {
    let old = row
        .entry((site.clone(), None))
        .or_insert(Entry::Function(id, source));
    let Entry::Function(target, entry) = old else {
        return Err(unsupported(site));
    };
    if *target != id || !(*entry == Src::Function(id) || *entry == source) {
        return Err(unsupported(site));
    }
    *entry = source;
    Ok(())
}

impl Compiler<'_> {
    // RegisterCalls.captured_dictionary. Local functions have no static
    // entry to publish. Put the slot on the enclosing declared function.
    // dictionary_slot relays it through the actual closure environments.
    fn dictionary_owner(&self, from: Option<usize>, site: &Node) -> Option<usize> {
        self.facts.enclosing_visit(from, site, |owner| {
            self.dictionaries.definitions.contains_key(owner)
                || self.members.entries.contains_key(owner)
        })
    }

    pub(super) fn bind_dictionaries(&mut self) -> Check<()> {
        let facts = self.facts;
        if facts.methods.is_empty() && facts.floor_calls.is_empty() {
            return Ok(());
        }
        let mut rows = FxHashMap::<usize, Row>::default();
        for (site, uses) in &facts.methods {
            for (&v, selection) in &uses.calls {
                let id = match selection {
                    Selection::Method(body) => *self
                        .members
                        .entries
                        .get(body)
                        .ok_or_else(|| unsupported(site))?,
                    Selection::Default(path) => {
                        let Some(Src::Function(id)) = self.library_function(path, site)? else {
                            return Err(unsupported(site));
                        };
                        id
                    }
                    Selection::Other if site.kind() == K::IndexTail => self.list_index_entry(0)?,
                    _ => return Err(unsupported(site)),
                };
                let owner = self
                    .dictionary_owner(Some(v), site)
                    .ok_or_else(|| unsupported(site))?;
                record(rows.entry(owner).or_default(), site, id, Src::Function(id))?;
            }
        }
        for demand in &facts.floor_calls {
            let site = &demand.node;
            let v = demand.visit.ok_or_else(|| unsupported(site))?;
            let owner = &facts.visits[v].owner;
            if !site.ancestors().any(|n| &n == owner) {
                return Err(unsupported(site));
            }
            let old = rows
                .entry(v)
                .or_default()
                .entry((site.clone(), Some(demand.pos)))
                .or_insert(Entry::Minimum(demand.minimum));
            if !matches!(old, Entry::Minimum(b) if *b == demand.minimum) {
                return Err(unsupported(site));
            }
        }
        // A unique use can refer directly to a published closure. Only
        // relay when a source site occurs in multiple instantiations.
        let mut seen = FxHashSet::default();
        let mut repeated = FxHashSet::default();
        for i in 0..facts.visits.len() {
            let (site, _) = facts.dictionary_site(i);
            if !seen.insert(site) {
                repeated.insert(site);
            }
        }
        let mut layouts = FxHashMap::default();
        let mut cache = FxHashMap::default();
        let mut unbound = Vec::new();
        // Children have larger indices. A shared row is initialized once,
        // after its dependencies and before the first source initializer.
        for (v, visit) in facts.visits.iter().enumerate().rev() {
            let Some(row) = rows.remove(&v) else { continue };
            let &id = self
                .dictionaries
                .definitions
                .get(&visit.owner)
                .or_else(|| self.members.entries.get(&visit.owner))
                .ok_or_else(|| unsupported(&visit.owner))?;
            self.dictionaries.required.insert(id);
            let mut keys = row.keys().cloned().collect::<Vec<_>>();
            keys.sort_by_key(|(n, pos)| (n.text_range().start(), *pos));
            let layout = layouts.entry(id).or_insert_with(|| keys.clone());
            if *layout != keys {
                return Err(unsupported(&visit.owner));
            }
            let mut entries = Vec::with_capacity(keys.len());
            for (i, key) in keys.iter().enumerate() {
                let (node, pos) = key;
                let slot = i as u32;
                match (pos, row[key]) {
                    (None, Entry::Function(target, entry)) => {
                        self.dictionaries.bind(node, Binding::Slot(id, slot))?;
                        if entry == Src::Function(target) {
                            unbound.push((node.clone(), target));
                        }
                        self.edges[id as usize].push(target as usize);
                        entries.push(entry);
                    }
                    (Some(pos), Entry::Minimum(b)) => {
                        let binding = (id, slot);
                        let old = self
                            .dictionaries
                            .floors
                            .entry((node.clone(), *pos))
                            .or_insert(binding);
                        if *old != binding {
                            return Err(unsupported(node));
                        }
                        entries.push(Src::Minimum(b));
                    }
                    _ => return Err(unsupported(node)),
                }
            }
            let source = *cache
                .entry((id, entries))
                .or_insert_with_key(|(_, entries)| {
                    let captures = self.args(entries);
                    let slot = self.p.globals as u32;
                    self.p.globals += 1;
                    self.emit(Instr::Closure(0, id, captures));
                    self.emit(Instr::Publish(slot, Src::Local(0)));
                    Src::Global(slot)
                });

            let (site, from) = facts.dictionary_site(v);
            let head = if visit.method {
                site.clone()
            } else {
                direct_head(facts, &visit.owner, site)?
            };
            if (repeated.contains(site) || facts.methods.contains_key(&head))
                && let Some(parent) = self.dictionary_owner(from, &head)
            {
                record(rows.entry(parent).or_default(), &head, id, source)?;
            } else {
                self.dictionaries.bind(&head, Binding::Static(id, source))?;
            }
        }
        // Never enter a body without the dictionary it will project.
        for (key, target) in unbound {
            if self.dictionaries.required.contains(&target) {
                return Err(unsupported(&key));
            }
        }
        Ok(())
    }

    fn dictionary_slot(&mut self, site: &Node, id: u32, slot: u32) -> Check<Src> {
        let level = self
            .scopes
            .iter()
            .rposition(|s| s.function == Some(id as usize))
            .ok_or_else(|| unsupported(site))?;
        Ok(self.capture(Src::Up(slot), level))
    }

    pub(super) fn dictionary_floor(&mut self, site: &Node, pos: u32) -> Check<Src> {
        let &(id, slot) = self
            .dictionaries
            .floors
            .get(&(site.clone(), pos))
            .ok_or_else(|| unsupported(site))?;
        self.dictionary_slot(site, id, slot)
    }

    pub(super) fn dictionary_entry(&mut self, site: &Node, direct: Option<u32>) -> Check<Src> {
        match self.dictionaries.bindings.get(site) {
            Some(&Binding::Static(id, src)) if direct.is_none_or(|d| d == id) => {
                self.dependency(id);
                Ok(src)
            }
            Some(&Binding::Slot(id, slot)) => self.dictionary_slot(site, id, slot),
            _ => Err(unsupported(site)),
        }
    }
}
