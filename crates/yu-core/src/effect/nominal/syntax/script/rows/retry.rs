//! ModuleInterfaceCache.Demand.unchanged_reads. Between two partitions
//! of the same declaration group, published schemes are immutable.
//! Remember only a single missing dependency. Never keep this information
//! across initializers, edits or changes to a recursive component.
use super::*;

#[derive(Default)]
pub(super) enum Missing {
    #[default]
    None,
    Blocked(usize),
    Retry,
}

impl Missing {
    pub(super) fn wait(&mut self, target: usize) {
        match self {
            Self::None => *self = Self::Blocked(target),
            Self::Blocked(i) if *i == target => (),
            _ => *self = Self::Retry,
        }
    }
}

impl Schedule {
    // An optional lookup can change the path to a later blocking read.
    // Do not infer a dependency edge from a method that wasn't selected.
    pub(super) fn published<'a>(&mut self, f: &'a Definition) -> Option<&'a Arc<Scheme>> {
        let s = f.inferred.get();
        if s.is_none() {
            self.blocker = Missing::Retry;
        }
        s
    }

    pub(super) fn candidate<'a>(&'a mut self, f: &'a Definition) -> Option<&'a Arc<Scheme>> {
        self.published(f)
            .or_else(|| self.preview.as_ref()?.get(&std::ptr::from_ref(f)))
    }
}

#[derive(Default)]
pub(super) struct Suspensions {
    targets: Vec<Option<usize>>,
}

impl Suspensions {
    pub(super) fn waiting(&self, component: &[usize], group: &[Rc<Definition>]) -> bool {
        let [i] = component else { return false };
        let waiting = self
            .targets
            .get(*i)
            .copied()
            .flatten()
            .is_some_and(|target| group[target].inferred.get().is_none());
        #[cfg(test)]
        if waiting {
            tests::SKIPPED.update(|n| n + 1);
        }
        waiting
    }

    pub(super) fn record(&mut self, component: &[usize], size: usize, blocker: &Missing) {
        let [i] = component else { return };
        if let Missing::Blocked(target) = blocker {
            if self.targets.is_empty() {
                self.targets.resize(size, None);
            }
            self.targets[*i] = Some(*target);
        } else if let Some(slot) = self.targets.get_mut(*i) {
            *slot = None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    thread_local! {
        pub(super) static SKIPPED: Cell<usize> = const { Cell::new(0) };
    }

    #[test]
    fn publishing_a_method_wakes_its_client_but_not_an_unrelated_capture() {
        let lib = Prelude::standard().unwrap();
        let src = r#"struct shift {n:int} with:
    our s.add y = s.n+y
    our s.step = s.add 1
my seed = {say "seed"; 1+2}
my inner x = x+seed
our demand x = inner x
say (demand 5,(shift {n:7}).step)"#;
        SKIPPED.take();
        let script = lib.compile_script(src.into()).unwrap();
        assert!(SKIPPED.take() > 0);
        let mut out = Vec::new();
        script.run(&mut out, 100).unwrap();
        assert_eq!(out, b"seed\n(8, 8)\n");
    }

    #[test]
    fn a_new_cycle_must_reopen_both_methods() {
        let lib = Prelude::standard().unwrap();
        let src = r#"struct shift {n:int} with:
    our s.left k = if k == 0: s.n else: s.right (k-1)
    our s.right k = if k == 0: s.n+1 else: s.left (k-1)
my v = shift {n:7}
say (v.left 2,v.right 2)"#;
        let script = lib.compile_script(src.into()).unwrap();
        let mut out = Vec::new();
        script.run(&mut out, 100).unwrap();
        assert_eq!(out, b"(7, 8)\n");
    }

    #[test]
    fn more_than_one_missing_interface_invalidates_the_shortcut() {
        let mut probe = Missing::None;
        probe.wait(3);
        probe.wait(3);
        assert!(matches!(probe, Missing::Blocked(3)));
        probe.wait(4);
        probe.wait(3);
        assert!(matches!(probe, Missing::Retry));
    }
}
