import Yulang.I144SymbolicApplicationC690

/-! The fixed interface's valuation-independent parameter type is itself
too restrictive, not just the current implementation. A symbolic
family application is typable at one valuation and untypable at
another. A total instance for an already obtainable parameter would
produce a false typing at the second valuation. -/
namespace Yulang.I144.C690.ValuationObstruction
open Interface (Entry Typed Valuation Admissible)
open Fragment (Program)
open Controls (send)
open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689

def applied : Resolved 1 := .app send.ast (.lit .bool)
def program : Program 1 1 := .family ⟨send.table,applied⟩
def positive : Valuation program := fun _ => .base .bool
def negative : Valuation program := fun _ => .base .int

def packet : SymbolicApplication.Packet send.table send.ast (.lit .bool) :=
  (SymbolicApplication.check send.table send.ast (.lit .bool)).get (by decide)

theorem program_in_F : Fragment.F program := by decide

theorem program_admissible : Admissible program := by
  simp [Admissible,program,send]

def result : Computation := packet.result positive

theorem valid_positive : packet.Holds positive := by
  change Common.Subtype (.base .bool) (.base .bool) ∧ Common.rowLe Common.rowEmpty Common.rowEmpty
  exact ⟨Common.subtype_refl _,Common.rowLe_refl _⟩

theorem invalid_negative : ¬ packet.Holds negative := by
  intro h
  change Common.Subtype (.base .bool) (.base .int) ∧ Common.rowLe Common.rowEmpty Common.rowEmpty at h
  exact (by decide : Inference.Base.bool ≠ .int) ((BaseOrder.base_iff _ _).mp h.1)

theorem positive_typed : Typed program positive result :=
  SymbolicApplication.admitted_result packet positive valid_positive

theorem negative_has_no_result (out : Computation) : ¬ Typed program negative out := by
  intro h
  exact invalid_negative ((SymbolicApplication.original_models packet negative out).mp h).1

theorem no_total_parameter_for_program (a : Interface.Scheme program) : a.Params → False :=
  fun p => negative_has_no_result _ (a.sound negative p)

theorem no_entry_exact (entry : Entry) : ¬ Interface.ExactInFC690 entry := by
  intro exactness
  obtain ⟨a,_,p,_⟩ := (exactness 1 1 program program_admissible program_in_F positive result).mp positive_typed
  exact no_total_parameter_for_program a p

theorem no_entry_principal (entry : Entry) : ¬ Interface.PrincipalInFC690 entry := by
  intro principal
  obtain ⟨a,_,same⟩ := principal 1 1 program program_admissible program_in_F ⟨positive,result,positive_typed⟩
  obtain ⟨p,_⟩ := (same positive result).mp positive_typed
  exact no_total_parameter_for_program a p

end Yulang.I144.C690.ValuationObstruction
