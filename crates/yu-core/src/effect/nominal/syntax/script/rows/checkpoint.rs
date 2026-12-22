//! Restore one whole linked header pass. A method can add an edge to
//! an earlier component, and dispatch sites can refer back to the
//! original callee by allocation identity. Keep the group together.
use super::*;
use editor::Members;

#[derive(Default)]
pub(in super::super) struct CheckedHeaders {
    saved: Option<Rc<Checked>>,
    preparing: Declarations,
    pub entry_functions: bool,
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
        if group.is_empty()
            || d.stored.active()
            || !d.casts.is_empty()
            || !d.decisions.reference_keys.borrow().is_empty()
            || group.iter().any(|f| f.inferred.get().is_some())
        {
            self.saved = None;
            return d.infer_linked_rows(group, waits);
        }
        let Some(Members::Inspect { types, locals, .. }) = d.selections else {
            self.saved = None;
            return d.infer_linked_rows(group, waits);
        };
        if let Some(old) = &self.saved
            && old.literals == literals
            && old.matches(group)
            && old.live_calls == live_calls(&old.headers, &old.plans)
        {
            for (f, checked) in group.iter().zip(&old.headers) {
                f.recursive.set(checked.recursive);
                if let Some(s) = &checked.scheme {
                    // A shared binding would also need a fresh weak key.
                    debug_assert!(s.stored.is_none() && s.captures.is_none());
                    assert!(f.inferred.set(s.clone()).is_ok());
                }
            }
            if let Some(table) = waits {
                table.restore(group, &old.waits);
            }
            d.decisions.clone_from(&old.plans);
            types.borrow_mut().clone_from(&old.types);
            locals.borrow_mut().clone_from(&old.locals);
            #[cfg(test)]
            {
                self.reused = old.headers.iter().filter(|h| h.scheme.is_some()).count();
            }
            return Ok(());
        }
        // The same preconditions must hold even when the answer is
        // still pending. Its next opportunity is an initializer cut.
        let inputs = group.iter().map(|f| f.recursive.get()).collect::<Vec<_>>();
        d.infer_linked_rows(group, waits.as_deref_mut())?;
        self.saved = None;
        // Local groups contain definitions, not just site keys.
        if self.entry_functions
            && d.link.is_some_and(|link| {
                d.decisions
                    .local_groups
                    .keys()
                    .any(|k| matches!(link.source_of(k), Some(None)))
            })
        {
            return Ok(());
        }
        if group
            .iter()
            .filter_map(|f| f.inferred.get())
            .chain(local_schemes(&d.decisions))
            .any(|s| !s.closed_header())
        {
            return Ok(());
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
        self.saved = Some(Rc::new(Checked {
            declarations,
            literals,
            live_calls: live_calls(&headers, &d.decisions),
            waits: waits.map(|t| t.save(group)).unwrap_or_default(),
            headers,
            types: types.borrow().clone(),
            locals: locals.borrow().clone(),
            plans: d.decisions.clone(),
        }));
        Ok(())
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
    declarations: Declarations,
    literals: Vec<(usize, Node)>,
    headers: Vec<Header>,
    types: HashMap<(usize, usize), String>,
    locals: HashMap<(usize, usize), String>,
    plans: Decisions,
    live_calls: usize,
    waits: retry::SavedWaits,
}

impl Scheme {
    fn closed_header(&self) -> bool {
        self.stored.is_none()
            && self.captures.is_none()
            && self.saved.is_none()
            && self.weak_names.is_empty()
    }
}

fn local_schemes(plans: &Decisions) -> impl Iterator<Item = &Arc<Scheme>> {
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

impl Checked {
    fn matches(&self, group: &[Rc<Definition>]) -> bool {
        self.headers.len() == group.len()
            && self.headers.iter().zip(group).all(|(h, f)| {
                h.body == f.body
                    && h.position == f.position
                    && h.entry == f.entry
                    && h.initial == f.recursive.get()
            })
    }
}
