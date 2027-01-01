//! Keep each connected set of headers together. A method can add an
//! edge to an earlier component, and dispatch sites can refer back to
//! the original callee by allocation identity. Only independent bundled
//! programs can be restored separately from an edited entry.
use super::*;
use editor::Members;

mod bundled;
#[cfg(not(target_family = "wasm"))]
pub(super) use bundled::{Pass, ProgramImages};
pub(in super::super) use bundled::ProgramPass;
mod programs;
mod providers;
#[cfg(test)]
mod tests;

#[derive(Default)]
pub(in super::super) struct CheckedHeaders {
    saved: Option<Rc<Checked>>,
    preparing: Declarations,
    pub entry_functions: bool,
    pub edited_functions: usize,
    #[cfg(test)]
    pub(in super::super) reused_programs: usize,
    #[cfg(test)]
    pub(in super::super) reused: usize,
    #[cfg(test)]
    pub(in super::super) reused_declarations: usize,
}

impl CheckedHeaders {
    pub fn next(&self) -> Self {
        Self {
            saved: self.saved.clone(),
            ..Self::default()
        }
    }

    pub fn literals(&self) -> &[(usize, Node)] {
        self.saved.as_ref().map_or(&[], |old| &old.literals)
    }

    pub fn binding(&mut self, d: &mut Driver<'_>, i: usize, item: &Node) -> Check<(String, Data)> {
        if let Some((site, name, f)) = self.saved.as_ref().and_then(|s| s.declarations.get(&i))
            && site == item
            && d.library.compiled_symbol(name, &f.body).is_none()
            && let Some(f) = f.unbound_copy()
        {
            #[cfg(test)]
            {
                self.reused_declarations += 1;
            }
            return Ok((name.clone(), Data::Function(Rc::new(f))));
        }
        let (name, value) = d.binding(&mut Env::at(Some(i)), item, None)?;
        // Entry declarations share only their immutable syntax. Their
        // definition must walk the ancestors of the current entry.
        if self.saved.is_none()
            && !(self.entry_functions
                && d.link
                    .is_some_and(|l| matches!(l.source_of(item), Some(None))))
            && let Data::Function(f) = &value
            && f.position == Some(i)
            && let Some(input) = f.unbound_copy()
        {
            self.preparing
                .insert(i, (item.clone(), name.clone(), input));
        }
        Ok((name, value))
    }

    pub fn check(
        &mut self,
        d: &mut Driver<'_>,
        group: &[Rc<Definition>],
        literals: Vec<(usize, Node)>,
        mut waits: Option<&mut LinkedWaits>,
    ) -> Check<()> {
        let declarations = std::mem::take(&mut self.preparing);
        if !Published::eligible(d, group) {
            self.saved = None;
            return d.infer_linked_rows(group, waits);
        }
        let Some(Members::Inspect { types, locals, .. }) = d.selections else {
            self.saved = None;
            return d.infer_linked_rows(group, waits);
        };
        if let Some(old) = &self.saved
            && self.edited_functions == 0
            && old.literals == literals
            && old.published.matches(group)
        {
            old.published.install(group, waits);
            d.decisions.clone_from(&old.published.plans);
            types.borrow_mut().clone_from(&old.types);
            locals.borrow_mut().clone_from(&old.locals);
            #[cfg(test)]
            {
                self.reused = old
                    .published
                    .headers
                    .iter()
                    .filter(|h| h.scheme.is_some())
                    .count();
            }
            return Ok(());
        }
        let inputs = initial_flags(group);
        let entry = self
            .saved
            .as_ref()
            .filter(|old| self.edited_functions != 0 && old.literals == literals)
            .and_then(|old| {
                old.published.restore_programs(
                    d,
                    group,
                    self.edited_functions,
                    waits.as_deref_mut(),
                )
            });
        #[cfg(test)]
        if entry.is_some() {
            self.reused_programs = group.iter().filter(|f| f.inferred.get().is_some()).count();
        }
        d.infer_linked_rows(entry.as_deref().unwrap_or(group), waits.as_deref_mut())?;
        self.saved =
            Published::capture(d, group, inputs, waits, self.entry_functions).map(|published| {
                Rc::new(Checked {
                    declarations: self
                        .saved
                        .as_ref()
                        .map_or_else(|| Rc::new(declarations), |s| s.declarations.clone()),
                    literals,
                    published,
                    types: types.borrow().clone(),
                    locals: locals.borrow().clone(),
                })
            });
        Ok(())
    }
}

// The editor retains observations across edits. Layout collection
// instead consumes a single result within the same compile_body call.
pub(in super::super) enum HeaderPass<'a> {
    Fresh,
    Editor(&'a mut CheckedHeaders),
    Record(&'a LayoutHeaders),
    Collect(&'a LayoutHeaders),
}

#[derive(Default)]
pub(in super::super) struct LayoutHeaders(std::cell::Cell<Option<Box<Published>>>);

/// A single execution may have a following check on the very same tree.
/// Only this pair sees the provisional headers. Never install them into
/// a different entry, an editor, a layout query or a saved program.
#[derive(Default)]
pub(in super::super) struct RunHeaders {
    pub remaining: std::cell::Cell<bool>,
    pub checking: std::cell::Cell<bool>,
    providers: providers::Shared,
    pending: std::cell::Cell<Option<Box<PendingMethods>>>,
    pub declarations: std::cell::Cell<Option<Vec<Node>>>,
    early: std::cell::Cell<Option<Box<Published>>>,
}

struct PendingMethods {
    group: Vec<Rc<Definition>>,
    inputs: Vec<bool>,
}

impl RunHeaders {
    pub fn start(&self, d: &mut Driver<'_>, group: &[Rc<Definition>]) -> Check<()> {
        let inputs = Published::eligible(d, group).then(|| initial_flags(group));
        d.start_methods(group)?;
        if d.sleeping.is_empty() {
            return Ok(());
        }
        // A file of methods may select every one of them. Postpone
        // the snapshot until the execution image has checked its roots.
        let Some(inputs) = inputs else {
            return Ok(());
        };
        if group
            .iter()
            .all(|f| f.receiver.as_ref().is_some_and(|r| !r.owner.is_empty()))
        {
            self.pending.set(Some(Box::new(PendingMethods {
                group: group.to_vec(),
                inputs,
            })));
            return Ok(());
        }
        if d.arrays.is_empty()
            && !d.stored.active()
            && d.cps.as_ref().is_none_or(|c| c.empty_header_evidence())
            && let Some(saved) = Published::capture(d, group, inputs, None, true)
        {
            self.early.set(Some(Box::new(saved)));
        }
        Ok(())
    }

    // A methods-only view has no computed bindings or user functions
    // that could tie the remaining headers to an expression's state.
    // Keep just its declaration sites, never the caller's decisions.
    pub fn finish_methods(&self, d: &Driver<'_>, root: &Node) {
        let pending = self.pending.take();
        if d.sleeping.is_empty() {
            return;
        }
        self.remaining.set(true);
        let Some(pending) = pending else {
            return;
        };
        let mut declarations = Vec::new();
        for item in root.children() {
            match item.kind() {
                K::StructDeclaration => declarations.push(item),
                K::OperatorChain | K::ForStatement | K::PostfixIfExpression => (),
                _ => return,
            }
        }
        if declarations.is_empty()
            || d.stored.active()
            || !d.arrays.is_empty()
            || !d.decisions.reference_keys.borrow().is_empty()
            || pending.group.iter().any(|f| {
                f.inferred.get().is_none() != d.sleeping.contains_key(&Rc::as_ptr(f))
                    || f.lifted.get().is_some()
            })
        {
            return;
        }
        self.declarations.set(Some(declarations));
        if pending.group.len() == d.sleeping.len() {
            return;
        }
        let Some(plans) = d
            .decisions
            .project(|site| site.ancestors().any(|n| n.kind() == K::StructDeclaration))
        else {
            return;
        };
        if plans.local_groups.is_empty()
            && let Some(saved) = Published::freeze(
                &pending.group,
                pending.inputs,
                None,
                std::borrow::Cow::Owned(plans),
            )
        {
            self.early.set(Some(Box::new(saved)));
        }
    }

    pub fn resume(&self, d: &mut Driver<'_>, group: &[Rc<Definition>]) -> bool {
        if let Some(saved) = self.early.take()
            && Published::eligible(d, group)
            && saved.matches(group)
            && graph::representations::closed_calls(
                saved
                    .headers
                    .iter()
                    .filter_map(|h| h.scheme.as_ref())
                    .chain(local_schemes(&saved.plans)),
                &saved.plans,
            )
        {
            saved.install(group, None);
            d.decisions = saved.plans;
            return true;
        }
        false
    }
}

impl HeaderPass<'_> {
    pub fn check(
        self,
        d: &mut Driver<'_>,
        group: &[Rc<Definition>],
        literals: Vec<(usize, Node)>,
        waits: Option<&mut LinkedWaits>,
    ) -> Check<()> {
        match self {
            Self::Editor(pass) => pass.check(d, group, literals, waits),
            Self::Record(cache) if Published::eligible(d, group) => {
                let inputs = initial_flags(group);
                let mut waits = waits;
                d.infer_linked_rows(group, waits.as_deref_mut())?;
                if let Some(published) = Published::capture(d, group, inputs, waits, true)
                    && d.arrays.is_empty()
                    && !d.stored.active()
                {
                    #[cfg(test)]
                    tests::recorded();
                    cache.0.set(Some(Box::new(published)));
                }
                Ok(())
            }
            Self::Collect(cache) => {
                // Validate before publishing anything to the new driver.
                // It is safe to miss even on the identical syntax trees.
                if let Some(saved) = cache.0.take()
                    && Published::eligible(d, group)
                    && saved.matches(group)
                    && graph::representations::closed_calls(
                        saved
                            .headers
                            .iter()
                            .filter_map(|h| h.scheme.as_ref())
                            .chain(local_schemes(&saved.plans)),
                        &saved.plans,
                    )
                {
                    #[cfg(test)]
                    tests::restored();
                    saved.install(group, waits);
                    d.decisions = saved.plans;
                    return Ok(());
                }
                d.infer_linked_rows(group, waits)
            }
            _ => d.infer_linked_rows(group, waits),
        }
    }
}

impl Published {
    fn eligible(d: &Driver<'_>, group: &[Rc<Definition>]) -> bool {
        // Local reference keys allocated during this pass travel in
        // Decisions. A nonempty input would also need the old numbering.
        !group.is_empty()
            && !d.stored.active()
            && d.casts.is_empty()
            && d.decisions.reference_keys.borrow().is_empty()
            && group.iter().all(|f| f.inferred.get().is_none())
    }

    fn install(&self, group: &[Rc<Definition>], waits: Option<&mut LinkedWaits>) {
        for (f, checked) in group.iter().zip(&self.headers) {
            checked.install(f);
        }
        if let Some(table) = waits {
            table.restore(group, &self.waits);
        }
    }

    fn capture(
        d: &Driver<'_>,
        group: &[Rc<Definition>],
        inputs: Vec<bool>,
        waits: Option<&mut LinkedWaits>,
        entry_functions: bool,
    ) -> Option<Self> {
        // Local groups contain definitions, not just site keys.
        if entry_functions
            && d.link.is_some_and(|link| {
                d.decisions
                    .local_groups
                    .keys()
                    .any(|k| matches!(link.source_of(k), Some(None)))
            })
        {
            return None;
        }
        Self::freeze(
            group,
            inputs,
            waits,
            std::borrow::Cow::Borrowed(&d.decisions),
        )
    }

    fn freeze(
        group: &[Rc<Definition>],
        inputs: Vec<bool>,
        waits: Option<&mut LinkedWaits>,
        plans: std::borrow::Cow<'_, Decisions>,
    ) -> Option<Self> {
        if group
            .iter()
            .filter_map(|f| f.inferred.get())
            .chain(local_schemes(&plans))
            .any(|s| !s.closed_header())
        {
            return None;
        }
        let headers: Vec<_> = group
            .iter()
            .zip(inputs)
            .map(|(f, initial)| Header {
                body: f.body.clone(),
                position: f.position,
                entry: f.entry,
                initial,
                recursive: f.recursive.get(),
                scheme: f.inferred.get().cloned(),
            })
            .collect();
        Some(Self {
            live_calls: live_calls(&headers, &plans),
            waits: waits.map(|t| t.save(group)).unwrap_or_default(),
            headers,
            plans: plans.into_owned(),
        })
    }
}

// Record the preconditions even for pending definitions. A later
// initializer cut may publish their first inferred scheme.
fn initial_flags(group: &[Rc<Definition>]) -> Vec<bool> {
    group.iter().map(|f| f.recursive.get()).collect()
}

impl Header {
    fn install(&self, f: &Definition) {
        f.recursive.set(self.recursive);
        if let Some(s) = &self.scheme {
            debug_assert!(s.closed_header());
            assert!(f.inferred.set(s.clone()).is_ok());
        }
    }
}

struct Header {
    body: Node,
    position: Option<usize>,
    entry: Option<usize>,
    initial: bool,
    recursive: bool,
    scheme: Option<Arc<Scheme>>,
}

type Declarations = rustc_hash::FxHashMap<usize, (Node, String, Definition)>;

struct Checked {
    declarations: Rc<Declarations>,
    literals: Vec<(usize, Node)>,
    published: Published,
    types: HashMap<(usize, usize), editor::Selected>,
    locals: HashMap<(usize, usize), String>,
}

struct Published {
    headers: Vec<Header>,
    plans: Decisions,
    live_calls: usize,
    waits: retry::SavedWaits,
}

impl Scheme {
    pub(super) fn closed_header(&self) -> bool {
        self.stored.is_none()
            && self.captures.is_none()
            && self.saved.is_none()
            && self.weak_names.is_empty()
    }
}

fn local_schemes(plans: &Decisions) -> impl Iterator<Item = &Arc<Scheme>> + Clone {
    plans
        .local_groups
        .values()
        .flat_map(|group| &group.functions)
        .filter_map(|(_, value)| value.row_definition())
        .flat_map(|f| f.inferred.get().into_iter().chain(f.lifted.get()))
}

// An ephemeral callee can already be gone at publication. Each
// retained weak reference can become dead but can never become live
// again. In a fixed set of immutable plans, equal counts therefore
// certify that every live call still has its original allocation.
fn live_calls(headers: &[Header], plans: &Decisions) -> usize {
    let calls: usize = headers
        .iter()
        .filter_map(|h| h.scheme.as_ref())
        .chain(local_schemes(plans))
        .map(|s| {
            s.dispatch.as_ref().map_or(0, |b| b.live_calls())
                + usize::from(s.forwarding.as_ref().is_some_and(|l| l.linked()))
        })
        .sum();
    calls
        + plans
            .lambdas
            .values()
            .map(|b| b.live_calls())
            .sum::<usize>()
        + plans
            .representation_calls
            .values()
            .filter(|a| a.linked())
            .count()
}

impl Published {
    fn matches(&self, group: &[Rc<Definition>]) -> bool {
        self.headers.len() == group.len()
            && self.headers.iter().zip(group).all(|(h, f)| {
                h.body == f.body
                    && h.position == f.position
                    && h.entry == f.entry
                    && h.initial == f.recursive.get()
            })
            && self.live_calls == live_calls(&self.headers, &self.plans)
    }
}
