import Yulang.I144RejectionC690

/-! A counterexample to full coverage of the *fixed current executable*,
not to the stable fragment or the existence of a suitable solver.
No execution-success check is added to F. -/
namespace Yulang.I144.C690.ActualGap
open Interface (Admissible Typed Outcome Valuation)
open Fragment (F Program)
open Controls (familyUnit familyPair send)
open EntryPoint (run)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C689
open Yulang.I143.C687

def valuation : Valuation familyUnit := fun _ => .base .bool
def unitValue : Computation := (.base .unit,Common.rowEmpty)

theorem family_unit_in_fragment : F familyUnit := by decide

theorem family_unit_admissible : Admissible familyUnit := by
  simp [Admissible,familyUnit,send]

theorem family_unit_typed : Typed familyUnit valuation unitValue :=
  CommonEffectRecursiveSource.Typing.lit (Yulang.I143.C679.LetEta.comp_refl _)

theorem family_unit_actual :
    run familyUnit = .deferred (.family ⟨send.table,.lit .unit⟩) := by rfl

theorem family_unit_empty_list : (run familyUnit).results = [] := by
  rw [family_unit_actual]
  rfl

theorem paired_symbolic_in_fragment : F familyPair := by decide

theorem paired_symbolic_admissible : Admissible familyPair := by
  simp [Admissible,familyPair,send]

theorem paired_symbolic_actual :
    run familyPair = .deferred (.family ⟨send.table,.pair send.ast send.ast⟩) := by rfl

theorem fixed_exact_counterexample : ¬ EntryPoint.FixedExactC690 := by
  intro supposed
  obtain ⟨a,found,_⟩ := (supposed 1 1 familyUnit family_unit_admissible family_unit_in_fragment
    valuation unitValue).mp family_unit_typed
  rw [family_unit_empty_list] at found
  exact List.not_mem_nil found

theorem fixed_principal_counterexample : ¬ EntryPoint.FixedPrincipalC690 := by
  intro supposed
  obtain ⟨a,found,_⟩ := supposed 1 1 familyUnit family_unit_admissible family_unit_in_fragment
    ⟨valuation,unitValue,family_unit_typed⟩
  rw [family_unit_empty_list] at found
  exact List.not_mem_nil found

end Yulang.I144.C690.ActualGap
