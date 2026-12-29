//! Reopen retained definitions only on a lexical read. The ordinary
//! solver checks the inserted function even when nothing calls it.
use super::super::super::super::branch::recursion::Library;
use super::super::super::bindings::Declaration;
use super::*;
use std::cell::OnceCell;

pub(in super::super::super) struct Deferred<'a> {
    // Statement positions include expressions. The solver's indices do not.
    slots: Vec<Option<Slot<'a>>>,
    public: usize,
    edge_count: usize,
    gap: insertion::Insertion,
    header: GreenNode,
}

struct Slot<'a> {
    declaration: &'a Rc<Declaration>,
    scheme: &'a Arc<Scheme>,
    value: OnceCell<Box<Data>>,
}

impl<'old> Revision<'old> {
    // Nothing is published by this probe. A miss anywhere, even at the
    // last dependency, leaves the normal header pass entirely intact.
    pub(in super::super::super) fn deferred<'a>(
        &self,
        d: &Driver<'a>,
        items: &modules::Statements,
    ) -> Option<(usize, Box<Deferred<'a>>)>
    where
        'old: 'a,
    {
        let modules::Statements::Indexed(flat) = items else {
            return None;
        };
        let inserted = &self.name_insertion.as_ref()?.statements;
        let position = inserted.end - 1;
        let old = self.old;
        let edges = old.edges.as_ref()?;
        let n = edges.len();
        let link = d.link?;
        if n == 0
            || !self.next.objects.acyclic_extension()
            || old.environment.len() != n
            || old.entries.len() != n
            || old.order.as_ref()?.len() != n
            || link.file_binding_count() != n + 1
        {
            return None;
        }
        // The new spelling was absent from the whole old file. Require
        // independence in the other direction too: no lexical occurrence
        // of any file binding (even a shadowed one) in the new body.
        let added = items.get(position)?.green();
        let header = modules::binding_header(&added)?;
        let rhs = added
            .children()
            .filter_map(rowan::NodeOrToken::into_node)
            .last()?;
        let mut isolated = true;
        if !modules::function_header(header)
            || rhs.kind() != K::BindingBody.into()
            || !insertion::lexical_tokens(
                rhs,
                None,
                |_| true,
                |word| {
                    isolated &= !link.file_binding(word.text());
                },
            )
            || !isolated
        {
            return None;
        }

        let mut slots = Vec::with_capacity(items.len());
        let mut public = 0;
        let mut edge_count = 0;
        let mut at = None;
        let mut index = 0;
        for (i, item) in flat.nodes().enumerate() {
            if i == position {
                at = Some(index);
                slots.push(None);
                continue;
            }
            if item.kind() != K::BindingStatement.into() {
                slots.push(None);
                continue;
            }
            let prev = if i < inserted.start {
                i
            } else {
                i.checked_sub(inserted.len())?
            };
            let declaration = old.declarations.get(prev)?;
            if !declaration.matches_green(item) {
                return None;
            }
            let row = edges.get(index)?;
            let scheme = old.checked_singleton(index, item, row)?;
            edge_count += row.len();
            // The fresh file splice preserved the unique binding at each
            // retained position. Exports need its scheme, not its lexical
            // key. Actual reads still use ordinary lookup and file_local.
            debug_assert!(matches!(
                link.at(i).declaration_key(declaration.name()),
                std::borrow::Cow::Borrowed(_)
            ));
            public += usize::from(declaration.public);
            slots.push(Some(Slot {
                declaration,
                scheme,
                value: OnceCell::new(),
            }));
            index += 1;
        }
        if index != n {
            return None;
        }
        #[cfg(test)]
        COUNTS.with(|c| c.set((c.get().0 + n, c.get().1)));
        Some((
            position,
            Box::new(Deferred {
                slots,
                public,
                edge_count,
                gap: insertion::Insertion { at: at? },
                header: header.to_owned(),
            }),
        ))
    }

    pub(in super::super::super) fn infer_added(
        &mut self,
        d: &mut Driver<'_>,
        group: &[Rc<Definition>],
    ) -> Check<()> {
        // Keep normal diagnostics, plan tracking and scheme interning.
        // The independent row has no file targets, so its only temporary
        // ordinal is zero. Install the full graph only after it succeeds.
        debug_assert_eq!(group.len(), 1);
        d.infer_revision(group, self)?;
        let saved = d.deferred.as_ref().expect("verified insertion");
        let gap = saved.gap;
        let n = self.old.environment.len();
        debug_assert!(self.next.edges.as_ref().unwrap()[0].is_empty());
        self.isolated = Some((gap, saved.header.clone()));
        self.stats.reindexed_edges = saved.edge_count;
        self.stats.reused_components = n;
        self.stats.reused = n;
        self.stats.shared_declarations = n;
        Ok(())
    }
}

impl Snapshot {
    // checked_singleton established one entry for every dense index,
    // with dependencies in exact lexical order. The inserted function
    // has no outgoing edges. No old function can refer to its fresh name.
    pub(super) fn commit_isolated(
        &mut self,
        old: &mut Self,
        gap: insertion::Insertion,
        header: GreenNode,
    ) {
        let at = gap.at;
        let n = old.environment.len();
        self.environment = std::mem::take(&mut old.environment);
        self.environment.insert(at, header);
        self.edges = old.edges.take();
        self.order = old.order.take();
        let edges = Rc::make_mut(self.edges.as_mut().unwrap());
        let order = Rc::make_mut(self.order.as_mut().unwrap());
        let cut = gap.order_cut(order);

        let mut carry = self.entries.remove(&0);
        if let Some(c) = &mut carry {
            debug_assert!(c.inputs.dependencies.is_empty());
            c.inputs.members[0].0 = at;
        }
        self.entries = std::mem::take(&mut old.entries);
        if at < n {
            // Shift the row contents through the existing buckets. Even
            // earlier rows may depend on a later function. If the new
            // result was not cacheable, leave its bucket vacant.
            for (i, row) in edges.iter_mut().enumerate() {
                let c = self.entries.get_mut(&i).expect("complete singleton table");
                gap.relocate(&mut c.inputs);
                for (edge, (target, _)) in row.iter_mut().zip(&c.inputs.dependencies) {
                    *edge = *target;
                }
                if i >= at {
                    if let Some(prev) = &mut carry {
                        std::mem::swap(c, prev);
                    } else {
                        carry = self.entries.remove(&i);
                    }
                }
            }
            for group in order.iter_mut() {
                debug_assert_eq!(group.len(), 1);
                group[0] = gap.shift(group[0]);
            }
        }
        if let Some(last) = carry {
            self.entries.insert(n, last);
        }
        edges.insert(at, Candidates::new());
        order.insert(cut, smallvec::smallvec![at]);
    }

    // A complete set of portable singleton outputs and an acyclic graph
    // allow the same ordered input check in the old numbering. No target
    // is unresolved, and the insertion preserves every old lexical edge.
    fn checked_singleton(
        &self,
        i: usize,
        item: &rowan::GreenNodeData,
        edges: &[usize],
    ) -> Option<&Arc<Scheme>> {
        let c = self.entries.get(&i)?;
        let ([(j, syntax)], [scheme]) = (&c.inputs.members[..], &c.output[..]) else {
            return None;
        };
        if i != *j || !std::ptr::eq(&**syntax, item) || edges.len() != c.inputs.dependencies.len() {
            return None;
        }
        for (&target, (saved, interface)) in edges.iter().zip(&c.inputs.dependencies) {
            if target == i
                || target != *saved
                || !Arc::ptr_eq(self.entries.get(&target)?.output.first()?, &interface.0)
            {
                return None;
            }
        }
        Some(scheme)
    }
}

impl<'a> Deferred<'a> {
    pub(in super::super::super) fn header(&self, i: usize) -> Option<&Declaration> {
        Some(self.slots[i].as_ref()?.declaration)
    }

    pub(in super::super::super) fn public_count(&self) -> usize {
        self.public
    }

    pub(in super::super::super) fn get(
        &self,
        i: usize,
        item: &Node,
        library: &Library,
    ) -> Option<&Data> {
        let slot = self.slots[i].as_ref()?;
        Some(slot.value.get_or_init(|| {
            #[cfg(test)]
            COUNTS.with(|c| c.set((c.get().0, c.get().1 + 1)));
            debug_assert!(slot.declaration.matches(item));
            let (body, entry) = library
                .declaration_body(slot.declaration.name(), item)
                .expect("verified extension has a body for every declaration");
            debug_assert!(entry.is_none());
            let f = slot.declaration.definition(i, item, body, entry);
            assert!(f.inferred.set(slot.scheme.clone()).is_ok());
            Box::new(Data::Function(f))
        }))
    }

    pub(in super::super::super) fn scheme(&self, i: usize) -> &Arc<Scheme> {
        self.slots[i].as_ref().expect("deferred header").scheme
    }

    pub(in super::super::super) fn added_symbol(&self) -> usize {
        self.gap.at
    }
}

#[cfg(test)]
thread_local! {
    // Count checked slots separately from actual definition construction.
    static COUNTS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(test)]
impl Deferred<'_> {
    pub(super) fn take_counts() -> (usize, usize) {
        COUNTS.with(|c| c.take())
    }
}
