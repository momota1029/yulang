//! §6.1–3. Keep one code body and pass an immutable vector of method
//! entries in its environment. No runtime type test or global coherence.
use super::*;
use rustc_hash::FxHashSet;

#[derive(Default)]
pub(super) struct Dictionaries {
    pub definitions: FxHashMap<Node, u32>,
    pub required: FxHashSet<u32>,
    slots: FxHashMap<Node, (u32, u32)>,
    bindings: FxHashMap<(u32, Node), Src>,
}

impl Dictionaries {
    pub fn bound(&self, id: u32, site: &Node) -> Check<Src> {
        self.bindings
            .get(&(id, site.clone()))
            .copied()
            .ok_or_else(|| unsupported(site))
    }
}

fn direct_head(tail: &Node) -> Check<Node> {
    let mut head = tail.clone();
    while matches!(
        head.kind(),
        K::MlArgument | K::CallTail | K::ColonApplicationTail
    ) {
        head = head.prev_sibling().ok_or_else(|| unsupported(tail))?;
    }
    if head.kind() != K::IdentifierExpression {
        return Err(unsupported(tail));
    }
    Ok(head)
}

impl Compiler<'_> {
    pub(super) fn bind_dictionaries(&mut self) -> Check<()> {
        let mut sites = self.facts.methods.iter().collect::<Vec<_>>();
        sites.sort_by_key(|(site, _)| site.text_range().start());
        let mut widths = FxHashMap::default();
        let mut calls = FxHashMap::default();
        for (site, uses) in sites {
            let &id = self
                .dictionaries
                .definitions
                .get(&uses.owner)
                .ok_or_else(|| unsupported(site))?;
            self.dictionaries.required.insert(id);
            let width = widths.entry(id).or_insert(0);
            self.dictionaries.slots.insert(site.clone(), (id, *width));
            *width += 1;
            for (call, body) in &uses.calls {
                let &method = self
                    .members
                    .entries
                    .get(body)
                    .ok_or_else(|| unsupported(site))?;
                self.edges[id as usize].push(method as usize);
                calls
                    .entry((id, call.clone()))
                    .or_insert_with(Vec::new)
                    .push(method);
            }
        }
        let mut calls = calls.into_iter().collect::<Vec<_>>();
        calls.sort_by_key(|((id, call), _)| (*id, call.text_range().start()));
        let mut rows = FxHashMap::default();
        for ((id, call), entries) in calls {
            if entries.len() != widths[&id] as usize {
                return Err(unsupported(&call));
            }
            let head = direct_head(&call)?;
            let source = *rows
                .entry((id, entries))
                .or_insert_with_key(|(_, entries)| {
                    // Build once, before any source initializers run.
                    let captures = self.args(
                        &entries
                            .iter()
                            .copied()
                            .map(Src::Function)
                            .collect::<Vec<_>>(),
                    );
                    let slot = self.p.globals as u32;
                    self.p.globals += 1;
                    self.emit(Instr::Closure(0, id, captures));
                    self.emit(Instr::Publish(slot, Src::Local(0)));
                    Src::Global(slot)
                });
            let old = self
                .dictionaries
                .bindings
                .entry((id, head))
                .or_insert(source);
            if *old != source {
                return Err(unsupported(&call));
            }
        }
        Ok(())
    }

    pub(super) fn dictionary_method(&mut self, site: &Node) -> Check<Src> {
        let &(id, slot) = self
            .dictionaries
            .slots
            .get(site)
            .ok_or_else(|| unsupported(site))?;
        let level = self
            .scopes
            .iter()
            .rposition(|s| s.function == Some(id as usize))
            .ok_or_else(|| unsupported(site))?;
        Ok(self.capture(Src::Up(slot), level))
    }
}
