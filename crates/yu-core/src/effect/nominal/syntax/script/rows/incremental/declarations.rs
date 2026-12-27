//! Reuse checked single-function inputs across local edits. Index by
//! statement, including intervening expressions and REPL separators.
use super::super::super::super::modules::Link;
use super::super::super::bindings::Declaration;
use super::*;

#[derive(Default)]
pub(super) struct Declarations(Vec<Option<Rc<Declaration>>>);

impl Declarations {
    pub(super) fn get(&self, i: usize) -> Option<&Rc<Declaration>> {
        self.0.get(i)?.as_ref()
    }

    fn inherit(&mut self, old: &Self, items: &[Node], change: &Change) {
        // Root child ordinals count LF tokens. The number of statements
        // before any boundary is the number of even ordinals below it.
        let (start, old_end, new_end) = match change {
            Change::Declaration { removed, added, .. } => (
                removed.start.div_ceil(2),
                removed.end.div_ceil(2),
                (removed.start + added).div_ceil(2),
            ),
            _ => (0, 0, 0),
        };
        self.0 = items
            .iter()
            .enumerate()
            .map(|(i, item)| {
                let prev = if i < start {
                    i
                } else {
                    i.checked_sub(new_end)? + old_end
                };
                old.get(prev).filter(|f| f.matches(item)).cloned()
            })
            .collect();
    }
}

// The old table has one owner again when compile_reporting drops its link.
// Keep the undo record until the entire revision has succeeded.
impl Drop for Revision<'_> {
    fn drop(&mut self) {
        if let Some(insertion) = self.name_insertion.take() {
            self.old.names.borrow_mut().undo(insertion);
        }
    }
}

impl Revision<'_> {
    pub(in super::super::super) fn file_scope(
        &mut self,
        items: &modules::Statements,
    ) -> Check<Link> {
        if self.reuse_front
            && self.plain_script()
            && let Some(change) = &self.change
        {
            if let Change::Declaration {
                removed,
                added,
                fresh: true,
                ..
            } = change
            {
                let start = removed.start.div_ceil(2);
                let end = (removed.start + added).div_ceil(2);
                if let Some((scope, insertion)) =
                    self.old.names.borrow_mut().insert(items, start..end)
                {
                    self.stats.reused_names = scope.file_binding_count() - 1;
                    self.name_insertion = Some(insertion);
                    // Until publication the new vector holds just the inserted slots.
                    self.next.declarations.0.resize(end - start, None);
                    return Ok(scope);
                }
            }
            self.next
                .declarations
                .inherit(&self.old.declarations, items.all(), change);
        }
        let old = self.old.names.borrow();
        let cache = self.reuse_front.then_some((
            &*old,
            self.next.names.get_mut(),
            &mut self.stats.reused_names,
        ));
        Link::file_scope(items.all(), cache, |i| {
            self.next.declarations.get(i).map(|f| f.name())
        })
    }

    pub(in super::super::super) fn binding(
        &mut self,
        d: &mut Driver<'_>,
        i: usize,
        item: &Node,
        public: bool,
    ) -> Check<(String, Data)> {
        let input = &mut self.next.declarations;
        // The old slots remain read-only until the entire check succeeds.
        let (saved, slot) = if let Some(gap) = &self.name_insertion {
            let range = &gap.statements;
            if range.contains(&i) {
                (None, Some(i - range.start))
            } else {
                let old = if i < range.start { i } else { i - range.len() };
                (
                    self.old.declarations.get(old).filter(|f| f.matches(item)),
                    None,
                )
            }
        } else {
            (input.get(i), Some(i))
        };
        if let Some(saved) = saved
            && let Some(opened) = saved.open(d, i, item)
        {
            self.stats.shared_declarations += 1;
            return Ok(opened);
        }
        self.stats.read_declarations += 1;
        let (name, value) = d.binding(&mut Env::at(Some(i)), item, None)?;
        if self.reuse_front
            && let Some(slot) = slot
        {
            let saved = Declaration::record(item, &name, &value, public).map(Rc::new);
            if slot < input.0.len() {
                input.0[slot] = saved;
            } else if saved.is_some() {
                input.0.resize(slot, None);
                input.0.push(saved);
            }
        }
        Ok((name, value))
    }
}

impl Snapshot {
    pub(super) fn commit_names(&mut self, old: &mut Self, insertion: modules::NameInsertion) {
        self.names = std::mem::take(&mut old.names);
        let at = insertion.statements.start;
        let slots = &mut old.declarations.0;
        // Trailing expressions need not have occupied slots in the old file.
        if slots.len() < at {
            slots.resize(at, None);
        }
        slots.splice(at..at, self.declarations.0.drain(..));
        std::mem::swap(&mut self.declarations, &mut old.declarations);
    }
}
