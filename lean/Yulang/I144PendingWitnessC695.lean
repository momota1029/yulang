import Yulang.I144BoundedWitnessCheckerC695
import Yulang.I144UniversalShadowControlsC695

namespace Yulang.I144.C695.Shadow
open C690.Fragment (Program)
open C690.Interface (Typed)
open Core.PresenceGeneration (Comp)
open Yulang.I142.C677 (Input)
open CommonEffectRequestGeneration (Computation)

structure Evidence (r : Refined i n) where
  output : Computation
  source : Typed (Program.ground (n := n) i) () output
  original : r.before.Holds () output
  normalized : ∃ p, r.packet.check Fin.elim0 () p ∧
    Comp.le Common.model (r.packet.read Fin.elim0 () p) output

def certify (r : Refined i n) (positive : C694.Positive i) : Evidence r :=
  have actual := (C690.Rejection.deferred_models r.before () positive.val).mpr positive.property
  ⟨positive.val,positive.property,actual,(r.models () positive.val).mp actual⟩

inductive Inspected (i : Input s) (n : Nat) where
  | unchanged (st : PendingView i n)
  | witnessed (r : Refined i n) (w : Evidence r)

def Inspected.shadow : Inspected i n → PendingView i n
  | .unchanged st => st
  | .witnessed r _ => .clarified r

def attachEvidence (old : PendingView i n) (w : Unit → Option (C694.Positive i)) : Inspected i n :=
  match old with
  | .unchanged _ => .unchanged old
  | .clarified r => match w () with
    | none => .unchanged old
    | some pr => .witnessed r (certify r pr)

theorem attachment_same_shadow (old : PendingView i n) (w : Unit → Option (C694.Positive i)) :
    (attachEvidence old w).shadow = old := by
  cases old with
  | unchanged v => rfl
  | clarified r => cases h : w () <;> simp [attachEvidence,Inspected.shadow,h]

def inspect (cut credit : Nat) (guided : Bool) (i : Input s) : Inspected i n :=
  attachEvidence (explain i) (fun _ => (Bounded.probe cut credit guided i).2)

theorem inspect_same_entry (cut credit : Nat) (guided : Bool) (i : Input s) :
    (inspect (n := n) cut credit guided i).shadow.view = run (.ground i) := by
  rw [inspect,attachment_same_shadow,explain_same_view]

theorem evidence_actual_without_resolving (cut credit : Nat) (guided : Bool) (i : Input s)
    (r : Refined i n) (w : Evidence r) (h : inspect cut credit guided i = .witnessed r w) :
    legacy (.ground i) = .deferred r.before
    ∧ (run (Program.ground (n := n) i)).remaining = some r.before
    ∧ (run (Program.ground (n := n) i)).plans = []
    ∧ (run (Program.ground (n := n) i)).rejects = false
    ∧ Typed (Program.ground (n := n) i) () w.output
    ∧ r.before.Holds () w.output
    ∧ (∃ p, r.packet.check Fin.elim0 () p ∧ Comp.le Common.model (r.packet.read Fin.elim0 () p) w.output) := by
  have found : explain i = .clarified r := by
    rw [← attachment_same_shadow (explain i) (fun _ => (Bounded.probe cut credit guided i).2)]
    change (inspect cut credit guided i).shadow = _
    rw [h]
    rfl
  have stayed := not_an_answer i r found
  rw [explain_same_view] at stayed
  exact ⟨authentic_pending_refinement i r found,stayed.1,stayed.2.1,stayed.2.2,w.source,w.original,w.normalized⟩

end Yulang.I144.C695.Shadow
