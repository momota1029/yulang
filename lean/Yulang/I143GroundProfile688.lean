import Yulang.I143MaskedSingleton688

/-! Verify a finite declaration menu once, instead of using a primitive
per-request ground receipt premise. Authored names and invariant
specializations remain distinct; this does not allocate symbolic keys. -/
namespace Yulang.I143.C688.GroundProfile
open Yulang.I143.C687
open FiniteGroundFamilies
open SymbolicGroundLink
open Yulang.I142.C677 (Input infer Declarative)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.Inference (Base)

def bases : List Base := [.int,.str,.bool,.unit]
theorem all_bases (b : Base) : b ∈ bases := by cases b <;> decide

def accepts (key : Nat) : Bool :=
  bases.all fun b => DirectReceipt.checked (FixedSend.input (Class.key ⟨key,b⟩) (.base b))

def check (keys : List Nat) : Bool := keys.all accepts

theorem member_checked (keys : List Nat) (ready : check keys = true) (k : Nat) (mem : k ∈ keys)
    (b : Base) : DirectReceipt.checked (FixedSend.input (Class.key ⟨k,b⟩) (.base b)) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp ready k mem) b (all_bases b)

theorem ready_projection (keys : List Nat) (ready : check keys = true)
    (s : SymbolicSend.Source n) (receipt : SymbolicSend.Scheme n)
    (chosen : SymbolicSend.compile s = some receipt) (member : receipt.request.declaration ∈ keys)
    (v : Fin n → Base) (ambient : List (SymbolicCenter.Ref n)) (i : Input 1)
    (real : project s ambient v = some i) : DirectReceipt.checked i = true := by
  have eq := Option.some.inj ((project_shape s receipt chosen ambient v).symm.trans real)
  subst i
  rw [GroundTableInvariance.direct_gate_same v (menu s ambient) receipt.request
    (lookup_references_present s receipt chosen ambient)]
  exact member_checked keys ready _ member _

theorem all_checked_projections_principal (keys : List Nat) (ready : check keys = true)
    (s : SymbolicSend.Source n) (receipt : SymbolicSend.Scheme n)
    (chosen : SymbolicSend.compile s = some receipt) (member : receipt.request.declaration ∈ keys)
    (v : Fin n → Base) (ambient : List (SymbolicCenter.Ref n)) (i : Input 1)
    (real : project s ambient v = some i) :
    ∃ a ∈ (infer i).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
      ∀ out, Declarative i out ↔ Comp.le Common.model (a.instantiate rr vv) out :=
  actual_projected_principal s receipt chosen ambient v i real
    (ready_projection keys ready s receipt chosen member v ambient i real)

end Yulang.I143.C688.GroundProfile
