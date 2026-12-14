//! The effective row graph is exported independently of the walk that
//! generated the value edges. Split each row into entry and observation
//! points so a protected request can bypass a listener on that row.
use super::super::families::Routes;
use super::*;
use std::{collections::BTreeSet, fmt::Write};

fn site(at: Id, e: &Exchange<Id>) -> String {
    let slot = |x: Option<(usize, Id)>| {
        x.map_or_else(|| "none".to_owned(), |(_, id)| format!("some {id}"))
    };
    format!("⟨{at},{},{}⟩", slot(e.payload), slot(e.reply))
}

impl Graph {
    pub(in super::super) fn family_evidence(
        &self,
        family: &Routes,
        links: &[(Id, Id)],
        empty: &HashSet<(Id, Key)>,
    ) -> Option<Box<str>> {
        if links.is_empty() || links.iter().any(|&(x, y)| !self.leaf(x) || !self.leaf(y)) {
            return None;
        }
        let base: Vec<_> = self
            .ports
            .iter()
            .enumerate()
            .flat_map(|(i, p)| p.before.iter().map(move |&j| (j, i)))
            .collect();
        let keys: BTreeSet<_> = family
            .requests
            .iter()
            .filter(|(_, q)| !q.consumed)
            .map(|(_, q)| q.key)
            .collect();
        let mut lanes = Vec::new();
        for key in keys {
            let mut rows = Vec::new();
            for (i, next) in self.next.iter().enumerate() {
                if self.handled.get(&i).is_some_and(|ks| ks.contains(&key))
                    || empty.contains(&(i, key))
                {
                    continue;
                }
                if let Some(exits) = self.exits.get(&i)
                    && !self.contract(i).is_some_and(|g| g.permission.allows(key.0))
                {
                    rows.extend(exits.iter().map(|&j| (2 * i, 2 * j)));
                } else {
                    rows.push((2 * i, 2 * i + 1));
                    rows.extend(next.iter().map(|&j| (2 * i + 1, 2 * j)));
                }
            }
            let sends: Vec<_> = family
                .requests
                .iter()
                .filter(|(_, q)| !q.consumed && q.key == key)
                .map(|(i, q)| site(2 * i, q))
                .collect();
            let arms: Vec<_> = family
                .arms
                .iter()
                .filter(|h| h.key == key)
                .map(|h| site(2 * h.action.unwrap() + 1, h))
                .collect();
            lanes.push(format!(
                "⟨{rows:?},[{}],[{}]⟩",
                sends.join(","),
                arms.join(",")
            ));
        }
        Some(format!("⟨{base:?},[{}],{links:?}", lanes.join(",")).into())
    }

    pub(in super::super) fn family_report(&self, root: Id, ty: &Ty) -> Option<Box<str>> {
        let graph = self.family_graph.as_ref()?;
        if self.members != [root]
            || self
                .ports
                .iter()
                .any(|p| p.lower != Bound::NEVER || p.upper.is_some())
        {
            return None;
        }
        let a = self.ports[root].arrow?;
        let b = self.ports[a.output].arrow?;
        let Ty::Arrow(x, row, tail) = ty else {
            return None;
        };
        let Ty::Arrow(y, row2, result) = &**tail else {
            return None;
        };
        if !row.result.is_empty()
            || !row2.result.is_empty()
            || !matches!(**x,Ty::Input(i,None) if i == a.input)
            || !matches!(**y,Ty::Input(i,None) if i == b.input)
        {
            return None;
        }
        let (out, item) = match &**result {
            Ty::List(id, t, None) if self.lists.get(&b.output) == Some(id) => (*id, &**t),
            t => (b.output, t),
        };
        let Ty::Output(vars, Bound::NEVER) = item else {
            return None;
        };
        Some(format!("{graph},{},{},{out},{vars:?}⟩", a.input, b.input).into())
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("\nnamespace FamilyChecks\nopen Fresh.Interval.UnionFlow Fresh.Interval.UnionFlow.FamilyRows\n");
    for (i, (shots, n)) in [
        (&[true][..], 1),
        (&[true], 0),
        (&[true], 2),
        (&[false], 1),
        (&[true, false], 1),
        (&[true, false], 2),
        (&[false, true], 2),
    ]
    .into_iter()
    .enumerate()
    {
        let arm = shots
            .iter()
            .map(|&replace| if replace { "h v (k())" } else { "h n (k())" })
            .collect::<Vec<_>>()
            .join(" + ");
        let get = if shots.len() == 1 { "get()" } else { "[get()]" };
        let put = "put x; ".repeat(n);
        let src = format!(
            "act state 'a:
    our put: 'a -> ()
    our get: () -> 'a
our h n (a:[state _] _) = catch a:
    state::put v,k -> {arm}
    state::get(),k -> h n (k n)
our put x = state::put x
our get () = state::get()
our work x = {{{put}{get}}}
our run n x = h n (work x)"
        );
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let scheme = &open.schemes().last().unwrap().1;
        let report = scheme
            .family_report
            .as_deref()
            .unwrap_or_else(|| panic!("{i}: {scheme:?}"));
        if i == 0 {
            // An extra read can give the same value and public type.
            // The client projection must not silently drop it.
            let extra = src.replace("put x; get()", "put x; get(); get()");
            assert_ne!(src, extra);
            let other = prelude.compile_script(extra.into()).unwrap();
            let changed = &other.schemes().last().unwrap().1;
            assert_eq!(scheme.to_string(), changed.to_string());
            assert!(changed.family_report.is_none());
        }
        let code = prelude
            .compile_script(format!("{src}\nrun 2 7").into())
            .unwrap();
        assert_eq!(
            code.schemes().last().unwrap().1.family_report.as_deref(),
            Some(report)
        );
        let roots = code.run(&mut Vec::new(), 512).unwrap();
        let [root] = roots.as_slice() else {
            panic!("{roots:?}")
        };
        let outputs: Vec<u64> = if shots.len() == 1 {
            vec![root.parse().unwrap()]
        } else {
            serde_json::from_str(root).unwrap()
        };
        writeln!(proof,"def sample{i} : State.Report × List Bool × Nat := {report}
abbrev d{i} := sample{i}.1
abbrev shots{i} := sample{i}.2.1
abbrev count{i} := sample{i}.2.2
example : shots{i} = {shots:?} ∧ count{i} = {n} := by decide +kernel
theorem ok{i} : State.check d{i} = true := by decide +kernel
example : State.check {{d{i} with published := []}} = false := by decide +kernel
example : State.check {{d{i} with edges := []}} = false := by decide +kernel
theorem scheme{i} {{α : Type}} (inputs : Fresh.Interval.UnionFlow.Env α) (output : Fresh.Interval.UnionFlow.Ty α) :
    (∀ i ∈ d{i}.published, Sub (inputs i) output) ↔ State.Admits d{i} inputs output :=
  State.scheme _ ok{i} _ _
theorem execution{i} {{α : Type}} (inputs : Fresh.Interval.UnionFlow.Env α) (output : Fresh.Interval.UnionFlow.Ty α)
    (h : State.Admits d{i} inputs output) {{a b : α}} (ha : inputs d{i}.initial a) (hb : inputs d{i}.written b) :
    ∀ x ∈ State.handle shots{i} a (State.work b count{i}), output x := by
  rw [State.evaluate]
  exact State.execution _ ok{i} shots{i} count{i} (by decide +kernel) (by decide +kernel) inputs output h ha hb
theorem uniform{i} {{α : Type}} (inputs : Fresh.Interval.UnionFlow.Env α) (read : Fresh.Interval.UnionFlow.Ty α)
    (start : ∃ s, inputs d{i}.initial s) :
    State.Admits d{i} inputs read ↔
      State.Handles shots{i} (inputs d{i}.initial) (State.allows (inputs d{i}.written) count{i}) read :=
  State.uniform _ _ _ (by decide +kernel) inputs read start
theorem observed{i} : State.handle shots{i} 2 (State.work 7 count{i}) = {outputs:?} := by rfl
#print axioms FamilyChecks.scheme{i}
#print axioms FamilyChecks.uniform{i}
#print axioms FamilyChecks.execution{i}
#print axioms FamilyChecks.observed{i}").unwrap();
    }
    proof.push_str("end FamilyChecks\n");
}
