import Yulang.I143GroundTableInvariance688

/-! Drop the primitive receipt premise for all four admissible base
specializations of the actual authored declaration 71. The statement
allows any number of symbolic slots and any ambient declaration table;
it does not quantify over arbitrary declaration IDs or non-base types. -/
namespace Yulang.I143.C688.ClosedGroundMenu
open Yulang.I143.C687
open FiniteGroundFamilies
open SymbolicGroundLink
open Yulang.I142.C677 (Input infer Declarative)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 500000 in
theorem fixed_receipt (b : Yulang.Inference.Base) :
    DirectReceipt.checked (FixedSend.input (Class.key ⟨71,b⟩) (.base b)) = true := by
  cases b <;> cbv

theorem projected_receipt (s : SymbolicSend.Source n) (receipt : SymbolicSend.Scheme n)
    (chosen : SymbolicSend.compile s = some receipt) (decl : receipt.request.declaration = 71)
    (v : Fin n → Yulang.Inference.Base) (outer : List (SymbolicCenter.Ref n))
    (i : Input 1) (real : project s outer v = some i) : DirectReceipt.checked i = true := by
  have eq := Option.some.inj ((project_shape s receipt chosen outer v).symm.trans real)
  subst i
  rw [GroundTableInvariance.direct_gate_same v (menu s outer) receipt.request
    (lookup_references_present s receipt chosen outer)]
  simpa only [specialise,decl] using fixed_receipt (v receipt.request.center)

theorem actual_principal (s : SymbolicSend.Source n) (receipt : SymbolicSend.Scheme n)
    (chosen : SymbolicSend.compile s = some receipt) (decl : receipt.request.declaration = 71)
    (v : Fin n → Yulang.Inference.Base) (outer : List (SymbolicCenter.Ref n))
    (i : Input 1) (real : project s outer v = some i) :
    ∃ a ∈ (infer i).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
      ∀ out, Declarative i out ↔ Comp.le Common.model (a.instantiate rr vv) out :=
  actual_projected_principal s receipt chosen outer v i real
    (projected_receipt s receipt chosen decl v outer i real)

theorem actual_complete (s : SymbolicSend.Source n) (receipt : SymbolicSend.Scheme n)
    (chosen : SymbolicSend.compile s = some receipt) (decl : receipt.request.declaration = 71)
    (v : Fin n → Yulang.Inference.Base) (outer : List (SymbolicCenter.Ref n))
    (i : Input 1) (real : project s outer v = some i) (c : Computation) :
    Declarative i c → ∃ a ∈ (infer i).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
      Comp.le Common.model (a.instantiate rr vv) c := by
  intro typed
  obtain ⟨a,mem,rr,vv,classify⟩ := actual_projected_principal s receipt chosen outer v i real
    (projected_receipt s receipt chosen decl v outer i real)
  exact ⟨a,mem,rr,vv,(classify c).mp typed⟩

end Yulang.I143.C688.ClosedGroundMenu
