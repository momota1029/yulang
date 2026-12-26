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

impl Revision<'_> {
    pub(in super::super::super) fn file_scope(&mut self, items: &[Node]) -> Check<Link> {
        if self.reuse_front
            && self.plain_script()
            && let Some(change) = &self.change
        {
            self.next
                .declarations
                .inherit(&self.old.declarations, items, change);
        }
        let cache = self.reuse_front.then_some((
            &self.old.names,
            &mut self.next.names,
            &mut self.stats.reused_names,
        ));
        Link::file_scope(items, cache, |i| {
            self.next.declarations.get(i).map(|f| f.name())
        })
    }

    pub(in super::super::super) fn binding(
        &mut self,
        d: &mut Driver<'_>,
        i: usize,
        item: &Node,
    ) -> Check<(String, Data)> {
        let input = &mut self.next.declarations;
        if let Some(saved) = input.get(i) {
            if let Some(opened) = saved.open(d, i, item) {
                self.stats.shared_declarations += 1;
                return Ok(opened);
            }
            input.0[i] = None;
        }
        self.stats.read_declarations += 1;
        let (name, value) = d.binding(&mut Env::at(Some(i)), item, None)?;
        if self.reuse_front
            && let Some(saved) = Declaration::record(item, &name, &value)
        {
            if input.0.len() <= i {
                input.0.resize(i + 1, None);
            }
            input.0[i] = Some(Rc::new(saved));
        }
        Ok((name, value))
    }
}
