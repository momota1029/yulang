//! §6.3. The graph has one row source per method occurrence. All
//! occurrences reopen the same slot of one dictionary. Export the
//! actual subtraction edges and the masks in the generalized result.
use super::*;
use std::fmt::Write;

impl Graph {
    pub(in super::super) fn dictionary_report(
        &self,
        root: Id,
        ty: &Ty,
        demands: &[Element],
    ) -> Option<Box<str>> {
        let [demand] = demands else { return None };
        let key = demand.key.as_ref()?;
        let [(slot, _), ..] = key.rows.as_slice() else {
            return None;
        };
        let first = self.ports[root].arrow?;
        let last = self.ports[first.output].arrow?;
        let Ty::Arrow(_, initial, out) = ty else {
            return None;
        };
        let Ty::Arrow(_, row, _) = out.as_ref() else {
            return None;
        };
        if self.members != [root]
            || !self.row_roots.is_empty()
            || self.template.is_some()
            || self.families.is_some()
            || !self.operations.is_empty()
            || !self.grants.is_empty()
            || !self.computations.is_empty()
            || !initial.result.is_empty()
            || key.rows.len() != self.elements.len()
            || row.result.len() != self.elements.len()
        {
            return None;
        }
        let mut paths = Vec::new();
        for (_, selector, _) in &self.elements {
            let selector = selector.as_ref()?;
            let [(label, id)] = selector.rows.as_slice() else {
                return None;
            };
            if label != slot
                || selector.declaration != key.declaration
                || !key.rows.contains(&(*label, *id))
                || self.contract(*id)?.permission != Permission::Glob
            {
                return None;
            }
            let removed = row.result.iter().find_map(|atom| match atom {
                Atom::Return(i, Transport::Call, keys, None) if i == id => Some(keys),
                _ => None,
            })?;
            paths.push(format!("⟨{id},{removed:?}⟩"));
        }
        Some(
            format!(
                "⟨{},{:?},{},[{}]⟩",
                last.latent,
                self.report_edges(),
                paths[0],
                paths[1..].join(",")
            )
            .into_boxed_str(),
        )
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(
        "namespace DictionaryChecks\nopen Fresh.Effect DictionaryRows\n
def answer : Trace 0 (List Nat) → List Nat
  | .ret xs => xs
  | .ask _ _ k => answer (k 7)\n",
    );
    let base = "act ask:
    our get: () -> int
role Read 'c 'k:
    type value
    type effects
    our c.left: 'k -> [effects] value
    our c.right: 'k -> [effects] value
struct obj {n:int} with:
    impl Read bool:
        type value=int
        type effects=[ask]
        our p.left i=ask::get()
        our p.right i=ask::get()";
    let left = "(catch x.left k: ask::get(),_ -> 23)";
    let right = "(catch x.right k: ask::get(),_ -> 23)";
    for (i, (a, b, expected)) in [
        (left, "x.right k", "(23, 7)"),
        ("x.left k", right, "(7, 23)"),
        (left, right, "(23, 23)"),
    ]
    .into_iter()
    .enumerate()
    {
        let source = format!(
            "{base}
our calls x k=({a},{b})"
        );
        let open = prelude.compile_script(source.as_str().into()).unwrap();
        let scheme = &open.schemes()[0].1;
        let graph = scheme
            .dictionary_report
            .as_ref()
            .unwrap_or_else(|| panic!("{scheme:?}"));
        let closed = prelude
            .compile_script(
                format!(
                    "{source}
our work ()=calls (obj {{n:1}}) true
our get ()=ask::get()
catch work(): ask::get(),k -> k 7"
                )
                .into(),
            )
            .unwrap();
        assert_eq!(
            closed.schemes()[0].1.dictionary_report.as_ref(),
            Some(graph)
        );
        let row = |i: usize| {
            closed.schemes()[i]
                .1
                .activate(&[], &[Default::default()])
                .unwrap()
                .steps
                .remove(0)
        };
        let input = row(2);
        let mark = input.iter().next().unwrap();
        let parent = mark.parent;
        let op = mark.op;
        let exposed = row(1);
        assert_eq!(exposed.is_empty(), i == 2);
        if i != 2 {
            assert_eq!(exposed, input);
        }
        let values = closed.run(&mut Vec::new(), 128).unwrap();
        assert_eq!(values, [expected]);
        let answers = values[0].replace('(', "[").replace(')', "]");
        let common = if i == 2 {
            format!("[⟨{parent},{op}⟩]")
        } else {
            "[]".to_owned()
        };
        writeln!(proof,"def r{i} : DictionaryRows.Report := {graph}
theorem valid{i} : r{i}.check = true := by decide +kernel
example : ({{ r{i} with first := {{ r{i}.first with removed := [(99,99)] }} }}).check = false := by decide +kernel
theorem common{i} (n : Nat) (input : Row n) (x : Mark n) :
    r{i}.output input x ↔ input x ∧ keep {common} x :=
  (r{i}.compression_iff valid{i} _).mpr
    (CollectorCheck.Report.agrees_iff _ _ |>.mp (by decide +kernel)) n input x
theorem serial{i} {{n : Nat}} (input target : Row n) (fallback : DictionaryRows.Use → Nat) :
    (∃ m, r{i}.Models input m ∧ ∀ y, m r{i}.result y → target (release y)) ↔
    ∀ body, (∀ c ∈ r{i}.calls, StateRows.safe input (body c)) →
      StateRows.safe target (batch fallback body r{i}.calls) :=
  r{i}.execution valid{i} fallback input target
theorem handlers{i} {{n : Nat}} (input target : Row n) :
    (∃ m, r{i}.Models input m ∧ ∀ y, m r{i}.result y → target (release y)) ↔
    ∀ (w : Nat) (p : DictionaryRows.Use → StateRows.Program w Nat Nat Nat),
      (∀ c ∈ r{i}.calls, (p c).Valid (r{i}.stage c)) →
      ∀ base cells body, (∀ c ∈ r{i}.calls, StateRows.safe input (body c)) →
        StateRows.safe target (r{i}.drive p base cells body r{i}.calls) :=
  r{i}.handlers valid{i} input target
theorem answers{i} : answer (batch (fun _ => 23)
    (fun _ => .ask (raw ⟨{parent},{op}⟩) 0 .ret) r{i}.calls) = {answers} := by decide +kernel
#print axioms common{i}
#print axioms serial{i}
#print axioms handlers{i}
#print axioms answers{i}").unwrap();
    }
    proof.push_str("end DictionaryChecks\n");
}
