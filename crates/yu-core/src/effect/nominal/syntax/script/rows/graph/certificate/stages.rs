//! Export per-key reachability problems before the compiler erases
//! dormant inputs. Check every gate against finite derivability in Lean.
use super::*;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Reports = BTreeSet<(String, Vec<Id>)>;

thread_local! {
    static PROBES: RefCell<Option<Reports>> = const { RefCell::new(None) };
}

pub(in super::super) fn record(
    g: &Graph,
    key: Option<Key>,
    mut queries: Vec<(Id, Id, Id)>,
    closed: &HashSet<Id>,
) {
    PROBES.with_borrow_mut(|out| {
        let Some(out) = out else { return };
        let mut edges = Vec::new();
        for (to, inputs) in g.rows.iter().enumerate() {
            if key.is_none_or(|k| !g.handled.get(&to).is_some_and(|xs| xs.contains(&k))) {
                edges.extend(inputs.iter().map(|&i| (i, to)));
            }
        }
        edges.sort_unstable();
        queries.sort_unstable();
        let mut blocked: Vec<_> = closed.iter().copied().collect();
        blocked.sort_unstable();
        out.insert((format!("⟨{edges:?},{queries:?}⟩"), blocked));
    });
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    let source = r#"act ask:
    our get: () -> int
my compose f (g: _ -> [ask] _) x = f (g x)
my source x = ask::get()
my drop (a: [ask] _) = 1
my stop (a: [ask] _) = catch a: ask::get(), k -> 10
my later (a: [ask] _) y = a
my delayed (a: [ask] _) f = f a
our ignored x = compose drop source x
our caught x = compose stop source x
our deferred x = compose later source x
our nested x = compose delayed source x stop"#;
    PROBES.set(Some(BTreeSet::new()));
    let script = prelude.compile_script(source.into()).unwrap();
    let data = PROBES.take().unwrap();
    let types: Vec<_> = script
        .schemes()
        .iter()
        .map(|(_, ty)| ty.to_string())
        .collect();
    assert_eq!(
        types,
        [
            "any -> int",
            "any -> int",
            "any -> any -> [ask] int",
            "any -> int"
        ]
    );
    assert!(data.iter().any(|(_, blocked)| blocked.is_empty()));
    assert!(data.iter().any(|(_, blocked)| !blocked.is_empty()));
    proof.push_str("\nnamespace StageChecks\nopen Composition.Stage\n");
    for (i, (probe, blocked)) in data.iter().enumerate() {
        writeln!(
            proof,
            "
def p{i} : Probe := {probe}
theorem routes{i} : ∀ k ∈ p{i}.gates, p{i}.Derives (.active k) ↔ k ∉ ({blocked:?} : List Nat) :=
  p{i}.certified _ (by decide +kernel)
#print axioms routes{i}"
        )
        .unwrap();
    }
    proof.push_str("end StageChecks\n");
}
