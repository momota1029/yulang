//! Check both transfer functions before displaying a shared residual.
//! No port IDs or permission lists come from the printed type.
use super::*;
use crate::effect::infer::Row;
use std::fmt::Write;

impl Graph {
    pub(in super::super) fn branches_report(&self, root: Id, ty: &Ty) -> Option<Box<str>> {
        if self.members != [root]
            || !self.row_roots.is_empty()
            || !self.calls.is_empty()
            || !self.boundaries.is_empty()
        {
            return None;
        }
        let Ty::Arrow(_, choose, out) = ty else {
            return None;
        };
        let Ty::Arrow(_, row, _) = out.as_ref() else {
            return None;
        };
        let selected = self.ports[self.ports[root].arrow?.output].arrow?;
        let input = self.computations.get(&selected.input)?;
        let paths = self.paths(input);
        if paths.len() < 2
            || !choose.result.is_empty()
            || !choose.arguments.is_empty()
            || paths.len() != row.arguments.len()
        {
            return None;
        }
        let mut emitted = Vec::new();
        for atom in &row.result {
            match atom {
                Atom::Op(op, None) => emitted.push((op.parent, op.op)),
                Atom::Return(_, Transport::Call, _, None) => (),
                _ => return None,
            }
        }
        if paths.len() + emitted.len() != row.result.len() {
            return None;
        }
        let mut reports = Vec::new();
        for (&path, (id, grant)) in paths.iter().zip(&row.arguments) {
            let allowed: &[u64] = match &grant.permission {
                Permission::Only(ids) => ids,
                Permission::Hidden => &[],
                Permission::Glob => return None,
            };
            if id != &path || self.contract(path) != Some(grant) {
                return None;
            }
            let removed = row.result.iter().find_map(|atom| match atom {
                Atom::Return(i, Transport::Call, keys, None) if *i == path => Some(keys),
                _ => None,
            })?;
            reports.push(format!("⟨{path},{allowed:?},{removed:?}⟩"));
        }
        let result = selected.latent;
        let selector = self.ports[root].arrow?.latent;
        let starts: Vec<_> = self
            .operations
            .iter()
            .map(|(i, op)| (*i, (op.parent, op.op)))
            .collect();
        let edges = self.report_edges();
        Some(
            format!(
                "⟨⟨{result},{edges:?},{},[{}]⟩,{selector},{starts:?},{emitted:?}⟩",
                reports[0],
                reports[1..].join(",")
            )
            .into_boxed_str(),
        )
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace BranchChecks\n");
    proof.push_str(OBSERVER);
    for (i, other) in ["b", "a"].iter().enumerate() {
        let src = format!(
            "act a:
    our get: () -> int
act b:
    our get: () -> int
my ha(x:[a] _) = catch x: a::get(), k -> ha(k 4)
my hb(x:[b] _) = catch x: b::get(), k -> hb(k 5)
our h c = if c: ha else: h{other}
our ra ()=a::get()
our rb ()=b::get()
my run c d = catch h c (if d: ra () else: rb ()):
    a::get(), k -> k 10
    b::get(), k -> k 20
(run true true, run true false, run false true, run false false)"
        );
        let script = prelude.compile_script(src.as_str().into()).unwrap();
        let schemes = script.schemes();
        let h = &schemes[0].1;
        let graph = h
            .branches_report
            .as_ref()
            .unwrap_or_else(|| panic!("{h:?}"));
        let raw = |j: usize| {
            schemes[j]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0)
        };
        let (a, b) = (raw(1), raw(2));
        let op = |r: &Row| {
            assert_eq!(r.len(), 1);
            let m = r.iter().next().unwrap();
            (m.parent, m.op)
        };
        let (ka, kb) = (op(&a), op(&b));
        assert_ne!(ka, kb);
        let mut protected = a.iter().next().unwrap().clone();
        protected.weight = vec![1, -1];
        let mut input = &a | &b;
        input.insert(protected);
        let expected = if i == 0 { input.clone() } else { &input - &a };
        assert_eq!(
            h.activate(&[], &[Row::new(), input]).unwrap().steps,
            [Row::new(), expected]
        );
        let roots = script.run(&mut Vec::new(), 256).unwrap();
        assert_eq!(
            roots,
            [if i == 0 {
                "(4, 20, 10, 5)"
            } else {
                "(4, 20, 4, 20)"
            }]
        );
        let values: Vec<_> = roots[0]
            .strip_prefix('(')
            .unwrap()
            .strip_suffix(')')
            .unwrap()
            .split(", ")
            .map(|x| x.parse::<u64>().unwrap())
            .collect();
        let (second, reply) = if i == 0 { (kb, 5) } else { (ka, 4) };
        writeln!(proof,"def c{i} : Selected.Choice := {graph}
theorem valid{i} : c{i}.check = true := by decide +kernel
def b{i} := c{i}.family.paths
theorem checked{i} : b{i}.check = true := by decide +kernel
example : ({{b{i} with first := {{b{i}.first with allowed := []}}}}).check = false := by decide +kernel
example : ({{b{i} with edges := []}}).check = false := by decide +kernel
theorem bound{i} {{n : Nat}} (q upper : Row n) (reply : Shared.Input → Key → Nat) :
    (∀ x, q x → b{i}.activate x → upper x) ↔
    ∀ i ∈ b{i}.first :: b{i}.rest, ∀ t : Trace n Nat, StateRows.safe q t →
      StateRows.safe upper ((Shared.Branches.reinstall i (reply i)).execute
        (b{i}.report i) 0 (fun _ => 0) t) :=
  b{i}.correspondence checked{i} reply q upper
example : b{i}.first.excluded = [{ka:?}] ∧ b{i}.rest.map Shared.Input.excluded = [[{second:?}]] :=
  by decide +kernel
theorem answers{i} : observe b{i} (key {ka:?}) (key {kb:?}) {reply} = some {values:?} := by rfl
#print axioms bound{i}
#print axioms answers{i}").unwrap();
    }
    proof.push_str("example : c1.disjoint = false := by decide +kernel\nend BranchChecks\n");
}

const OBSERVER: &str = r#"open Fresh.Effect
def observe (b : Shared.Branches) (a other : Key) (right : Nat) : Option (List Nat) := do
  let [second] := b.rest | none
  let run (i : Shared.Input) (v : Nat) (k : Key) : Option Nat :=
    let action : Trace 0 Nat := .ask (raw k) 0 .ret
    let p := Shared.Branches.reinstall i (fun _ => v)
    match p.execute (b.report i) 0 (fun _ => 0) action with
    | .ret x => some x
    | .ask op _ resume => do
      let r ← if op = raw a then some 10 else if op = raw other then some 20 else none
      let .ret x := resume r | none
      return x
  return [← run b.first 4 a, ← run b.first 4 other, ← run second right a, ← run second right other]
"#;
