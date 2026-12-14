//! Check the inferred operation-local constraints and row projection
//! on the same open definition. The two sends use unrelated types.
use super::*;
use crate::effect::infer::Row;
use std::fmt::Write;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(MODEL);
    for (i, arm) in [
        "k x",
        "h(k x)",
        "k x + k x",
        "h(k x) + k x",
        "k x + h(k x)",
        "h(k x) + h(k x)",
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "act relay:
    our echo: 'a -> 'a
our h(a:[relay] list int) = catch a: relay::echo x,k -> {arm}"
        );
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let h = &open.schemes()[0].1;
        let report = h
            .local_report
            .as_deref()
            .unwrap_or_else(|| panic!("{arm}: {h:?}"));
        let code = prelude
            .compile_script(
                format!(
                    r#"{src}
our send x=relay::echo x
our work n={{my a:int=send n; my b:str=send "ok"; if b=="ok": [a] else: [0]}}
our run n=h(work n)
my outside(a:[relay] list int)=catch a: relay::echo x,k -> outside(k x)
outside (run 7)"#
                )
                .into(),
            )
            .unwrap();
        let schemes = code.schemes();
        assert_eq!(schemes[0].1.local_report.as_deref(), Some(report));
        let row = |j: usize| {
            schemes[j]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0)
        };
        let sent = row(1);
        assert_eq!(sent.len(), 1);
        assert_eq!(sent, row(2));
        let mark = sent.iter().next().unwrap();
        assert!(mark.weight.is_empty());
        let target = (mark.parent, mark.op);
        let output = row(3);
        let results: Vec<_> = output
            .iter()
            .map(|mark| {
                assert!(mark.weight.is_empty());
                (mark.parent, mark.op)
            })
            .collect();
        assert_eq!(
            h.activate(&[], std::slice::from_ref(&sent)).unwrap().steps,
            std::slice::from_ref(&output)
        );
        let mut protected = mark.clone();
        protected.weight = vec![1, -1];
        let hidden = Row::from([protected]);
        assert_eq!(
            h.activate(&[], std::slice::from_ref(&hidden))
                .unwrap()
                .steps,
            [hidden]
        );
        let roots = code.run(&mut Vec::new(), 256).unwrap();
        let [root] = roots.as_slice() else {
            panic!("{roots:?}")
        };
        let values: Vec<u64> = serde_json::from_str(root).unwrap();
        writeln!(proof, "def d{i} : Sample := {report}
theorem valid{i} : d{i}.scope.check d{i}.edges = true := by decide +kernel
example : d{i}.allowed = d{i}.rows.allowed ∧ d{i}.target = {target:?} := by decide +kernel
example : d{i}.linked = true := by decide +kernel
example : ({{d{i}.scope with sinks := d{i}.scope.rigid :: d{i}.scope.sinks}}).check d{i}.edges = false := by decide +kernel
example : d{i}.scope.check ((d{i}.scope.sources.headD 0,d{i}.scope.rigid)::d{i}.edges) = false := by decide +kernel
theorem checked{i} (A : Type) :
    Exchange.check d{i}.target (Local.shots (A := A) d{i}.bits) d{i}.rows = true := by
  exact d{i}.checked A (by decide +kernel)
theorem result{i} {{n : Nat}} (A : Type) (input output : Row n) (P Q : Nat → Prop) :
    ((∀ x, P x → Q x) ∧ ∀ o, d{i}.rows.forced d{i}.rows.result input o → output o) ↔
    (∀ (B : Type) (ty : B → Prop) (other : Nat → B → Prop),
      ∃ port, d{i}.scope.Solution d{i}.edges ty other port) ∧
    Exchange.Covers d{i}.target (Local.shots (A := A) d{i}.bits) d{i}.rows input output P Q ∧
    ∀ t : Exchange.Tree n A A Nat, t.Fits input P →
      (Exchange.run d{i}.target (Local.shots d{i}.bits) d{i}.rows.mask (Local.freeze t)).Fits output Q := by
  simpa only [valid{i},true_and] using Local.inference d{i}.scope d{i}.edges _ _ _ (checked{i} A) input output P Q
theorem call{i} {{n : Nat}} (A : Type) (output : Row n) (P Q : Nat → Prop) :
    Exchange.Covers d{i}.target (Local.shots (A := A) d{i}.bits) d{i}.rows
      (Exchange.rawRow [key {target:?}]) output P Q ↔
      (∀ x, P x → Q x) ∧ ∀ o, Exchange.rawRow (List.map key {results:?}) o → output o :=
  Exchange.call _ _ _ (checked{i} A) _ _ (by decide +kernel) (by decide +kernel) output P Q
theorem observed{i} : observe {target:?} (Exchange.run d{i}.target (Local.shots d{i}.bits) d{i}.rows.mask
    (Local.freeze (request {target:?}))) = some {values:?} := by rfl
#print axioms LocalChecks.result{i}
#print axioms LocalChecks.call{i}
#print axioms LocalChecks.observed{i}").unwrap();
    }
    proof.push_str("end LocalChecks\n");
}

const MODEL: &str = r#"
namespace LocalChecks
open Fresh.Effect
structure Sample where
  scope : Local.Scope
  edges : Fresh.Components.Graph
  rows : StateRows.Report
  target : Pair
  allowed : List Nat
  bits : List Bool

def Sample.linked (s : Sample) :=
  s.edges.any fun (i,j) => i == s.scope.rigid && decide ((j,i) ∈ s.edges)

theorem Sample.checked (s : Sample) (A : Type)
    (ok : Exchange.check s.target (Local.shots (A := Unit) s.bits) s.rows = true) :
    Exchange.check s.target (Local.shots (A := A) s.bits) s.rows = true := by
  have same (B : Type) :
      (Local.shots (A := B) s.bits).any Exchange.bare = s.bits.any (!·) ∧
      (Local.shots (A := B) s.bits).filterMap Exchange.sends = [] := by
    simp [Local.shots,List.any_map,List.filterMap_map,Function.comp_def,Exchange.sends]
    congr
    funext b
    cases b <;> rfl
  simpa only [Exchange.check,(same A).1,(same A).2,(same Unit).1,(same Unit).2] using ok

abbrev Value := Nat ⊕ String
def request (op : Pair) : Exchange.Tree 0 Value Value Nat :=
  .ask (raw (key op)) [.inl 7] fun a =>
    .ask (raw (key op)) [.inr "ok"] fun b =>
      .ret (match a,b with | [.inl i],[.inr "ok"] => [i] | _,_ => [0])

def observe (op : Pair) : Exchange.Tree 0 Unit Unit Nat → Option (List Nat)
  | .ret xs => some xs
  | .ask o _ k => if o = raw (key op) then observe op (k []) else none
"#;
