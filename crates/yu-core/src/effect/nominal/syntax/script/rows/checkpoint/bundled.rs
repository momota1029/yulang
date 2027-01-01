//! CheckedPrefix.Bundled.run_exact. Only the linked standard programs
//! form an independent prefix. A file module may read the entry.
use super::*;
use crate::effect::nominal::syntax::{modules::Link, surface::Surface};
use std::cell::RefCell;

#[cfg(not(target_family = "wasm"))]
mod image;
#[cfg(not(target_family = "wasm"))]
pub(in super::super) use image::{Pass, ProgramImages};

// Native clients can alternate between two sets of standard imports.
// Keep one successful context per set, most recent first. Conserve the
// single-entry memory bound on Wasm.
const CAPACITY: usize = if cfg!(target_family = "wasm") { 1 } else { 2 };
thread_local! {
    static RECENT: RefCell<Vec<(Context, Rc<Saved>)>> = RefCell::new(Vec::with_capacity(CAPACITY));
}

// Keep the prefix and its deferred steps together. The latter contain
// weak calls into the *same* decoded dispatch graph.
struct Saved {
    first: Published,
    #[cfg(not(target_family = "wasm"))]
    later: Option<Rc<image::Replay>>,
    // Only a locally solved prefix needs exporting, at most once.
    #[cfg(not(target_family = "wasm"))]
    local: std::cell::Cell<bool>,
}

type Owners = Vec<(String, Arc<Scheme>)>;

// Preserve the environment before solving: after the pass the globals
// also include the very schemes that the reader has yet to restore.
fn owners(d: &Driver<'_>) -> Owners {
    let mut values: Owners = d
        .globals
        .names
        .iter()
        .filter_map(|(name, value)| {
            let scheme = value.row_definition()?.inferred.get()?;
            scheme.dispatch.as_ref()?;
            Some((name.to_owned(), scheme.clone()))
        })
        .collect();
    values.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    values
}

// The image and a saved solve must agree on everything
// observable by the library. In memory we also require identical trees.
#[derive(PartialEq, Eq)]
#[cfg_attr(not(target_family = "wasm"), derive(serde::Serialize))]
struct Context {
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    programs: Vec<(usize, Node)>,
    preamble: Vec<usize>,
    roles: Vec<String>,
    ids: Vec<(usize, usize)>,
    local: Vec<&'static str>,
    libraries: std::collections::BTreeSet<&'static str>,
    features: [bool; 16],
    manuscript: bool,
    waits: bool,
    render: Option<(&'static str, &'static str)>,
    owners: Vec<String>,
}

pub(in super::super::super) struct ProgramPass {
    key: Context,
    checked: Option<Rc<Saved>>,
    #[cfg(not(target_family = "wasm"))]
    delayed: image::Delayed,
    #[cfg(not(target_family = "wasm"))]
    workers: Option<image::Workers>,
}

impl ProgramPass {
    pub(in super::super::super) fn begin(
        d: &Driver<'_>,
        link: &Link,
        surface: &Surface,
        check_sites: bool,
        #[cfg_attr(target_family = "wasm", allow(unused_variables))] check_only: bool,
    ) -> Option<Self> {
        #[cfg(test)]
        if tests::DISABLED.get() {
            return None;
        }
        let Surface {
            root,
            sites,
            handlers,
            flow,
            args,
            float_rows,
            hdf5,
            read_stream,
            time,
            files,
            net,
            config,
            testing,
            math,
            math_type,
        } = surface;
        if link.flat
            || link.has_chapters()
            || !link.sources.is_empty()
            || link.program_files().next().is_none()
            || sites.infixes.has_imports()
            || *handlers
            || !sites.anchors.is_empty()
            || !sites.embeds.is_empty()
            || d.selections.is_some()
        {
            return None;
        }
        for item in root.children() {
            // No client implementation, new type or lexical scope can
            // enter the prefix. A client alias cannot change a free name
            // in a bundled module's own namespace.
            match item.kind() {
                K::UseDeclaration
                | K::OperatorChain
                | K::PostfixIfExpression
                | K::ForStatement
                | K::Manuscript => (),
                K::BindingStatement => {
                    item.first_child()?;
                }
                _ => return None,
            }
        }
        let programs = link.program_order();
        let ids = link.program_ids();
        if !ids.iter().map(|p| p.0).eq(programs.iter().map(|p| p.0)) {
            return None;
        }
        Some(Self {
            key: Context {
                programs,
                // Even a declaration-only import can shift nominal IDs.
                preamble: link.preamble_ids(),
                roles: link.preamble.named_roles.clone(),
                ids,
                owners: Vec::new(),
                local: sites.local_libraries.clone(),
                libraries: link.libraries.clone(),
                render: d.lib.render_site,
                features: [
                    d.may_use_any,
                    // case_blocks is read only by entry_warnings after this pass.
                    check_sites,
                    sites.parser_actions,
                    *flow,
                    *args,
                    *float_rows,
                    *hdf5,
                    *read_stream,
                    *time,
                    *files,
                    *net,
                    *config,
                    *testing,
                    *math,
                    *math_type,
                    d.cps.is_some(),
                ],
                manuscript: d.effects.manuscript.is_some(),
                waits: false,
            },
            checked: None,
            #[cfg(not(target_family = "wasm"))]
            delayed: image::Delayed::default(),
            #[cfg(not(target_family = "wasm"))]
            workers: check_only.then(|| image::Workers::new(d.lib)),
        })
    }

    pub(in super::super::super) fn check(
        &mut self,
        d: &mut Driver<'_>,
        group: &[Rc<Definition>],
        mut waits: Option<&mut LinkedWaits>,
    ) -> Check<()> {
        let link = d.link.expect("linked programs");
        if !Published::eligible(d, group) || !clean(d) {
            return d.infer_linked_rows(group, waits);
        }
        let mut programs = Vec::with_capacity(group.len());
        let mut entry = Vec::new();
        for f in group {
            if link.in_bundled_program(&f.body) {
                programs.push(f.clone());
            } else if f.unbound_module_function() && matches!(link.source_of(&f.body), Some(None)) {
                entry.push(f.clone());
            } else {
                return d.infer_linked_rows(group, waits);
            }
        }
        if programs.is_empty() {
            return d.infer_linked_rows(group, waits);
        }
        self.key.waits = waits.is_some();
        let current = owners(d);
        self.key.owners = current.iter().map(|(name, _)| name.clone()).collect();
        let installed = RECENT.with_borrow(|slots| {
            let (_, saved) = slots.iter().find(|(key, _)| *key == self.key)?;
            // Inspect prelude ownership before installing any new headers.
            #[cfg(not(target_family = "wasm"))]
            let replay = saved.later.as_ref().filter(|r| r.matches(&current));
            saved.first.restore(d, &programs, waits.as_deref_mut())?;
            #[cfg(not(target_family = "wasm"))]
            if let Some(replay) = replay {
                self.delayed = image::Delayed::Replay(replay.clone(), 0);
            }
            #[cfg(test)]
            tests::restored(&saved.first.headers);
            Some(saved.clone())
        });
        if let Some(saved) = installed {
            #[cfg(not(target_family = "wasm"))]
            if saved.local.get()
                && let Some(workers) = &mut self.workers
            {
                workers.promote = Some(current);
            }
            self.checked = Some(saved);
            return d.infer_linked_rows(&entry, waits);
        }

        #[cfg(not(target_family = "wasm"))]
        if let Some(saved) = image::read(
            &self.key,
            d,
            current,
            &mut self.delayed,
            self.workers.as_ref(),
        ) && saved
            .first
            .restore(d, &programs, waits.as_deref_mut())
            .is_some()
        {
            #[cfg(test)]
            image::restored(&saved.first.headers);
            if let Some(replay) = &saved.later {
                self.delayed = image::Delayed::Replay(replay.clone(), 0);
            }
            self.checked = Some(Rc::new(saved));
            return d.infer_linked_rows(&entry, waits);
        }

        let inputs = initial_flags(&programs);
        d.infer_linked_rows(group, waits.as_deref_mut())?;
        if clean(d)
            && programs.iter().any(|f| f.inferred.get().is_some())
            && let Some(plans) = d.decisions.project(|site| link.in_bundled_program(site))
        {
            self.checked =
                Published::freeze(&programs, inputs, waits, std::borrow::Cow::Owned(plans)).map(
                    |first| {
                        Rc::new(Saved {
                            first,
                            #[cfg(not(target_family = "wasm"))]
                            later: None,
                            #[cfg(not(target_family = "wasm"))]
                            local: std::cell::Cell::new(true),
                        })
                    },
                );
        }
        Ok(())
    }

    // Only inference can be replayed. The ordinary statement loop has
    // already run the initializer and computed the actual group at this cut.
    pub(in super::super::super) fn delayed(
        pass: Option<&mut Self>,
        d: &mut Driver<'_>,
        group: &[Rc<Definition>],
        waits: Option<&mut LinkedWaits>,
        cut: Option<usize>,
    ) -> Check<()> {
        #[cfg(not(target_family = "wasm"))]
        if let Some(pass) = pass {
            return pass.delayed.check(&pass.key, d, group, waits, cut);
        }
        #[cfg(target_family = "wasm")]
        let _ = (pass, cut);
        d.infer_linked_rows(group, waits)
    }

    pub(in super::super::super) fn publish(pass: Option<Self>) {
        if let Some(Self {
            key,
            checked: Some(saved),
            #[cfg(not(target_family = "wasm"))]
            workers,
            ..
        }) = pass
        {
            #[cfg(not(target_family = "wasm"))]
            if let Some(workers) = workers {
                workers.publish(&key, &saved);
            }
            // Promote only after the entire client succeeded. Program IDs
            // control eviction only. Restore always compares the full key.
            RECENT.with_borrow_mut(|slots| {
                slots.retain(|(old, _)| old.ids != key.ids);
                slots.truncate(CAPACITY - 1);
                slots.insert(0, (key, saved));
            });
        }
    }
}

impl Published {
    fn restore(
        &self,
        d: &mut Driver<'_>,
        programs: &[Rc<Definition>],
        waits: Option<&mut LinkedWaits>,
    ) -> Option<()> {
        if !self.matches(programs) {
            return None;
        }
        // Some calls (e.g. any in the typesetter) target a prelude
        // scheme. Require that exact allocation in this driver.
        let prelude: Vec<_> = d
            .globals
            .names
            .values()
            .filter_map(Data::row_definition)
            .filter_map(|f| f.inferred.get())
            .collect();
        let schemes = self
            .headers
            .iter()
            .filter_map(|h| h.scheme.as_ref())
            .chain(local_schemes(&self.plans))
            .chain(prelude);
        if !graph::representations::closed_calls(schemes, &self.plans) {
            return None;
        }
        self.install(programs, waits);
        d.decisions.copy_sites(&self.plans, |_| true);
        Some(())
    }
}

fn clean(d: &Driver<'_>) -> bool {
    !d.stored.active()
        && d.arrays.is_empty()
        && d.cps.as_ref().is_none_or(|c| c.empty_header_evidence())
}

#[cfg(test)]
mod tests;
