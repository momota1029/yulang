import Yulang.I144OuterProofsC691

/-! The old *interface* obstruction is removed. A distinct obstruction
now comes from incomplete compositional coverage of lexical binders.
Both are stated on actual source programs and actual entry outcomes. -/
namespace Yulang.I144.C691.Boundary
open C690.Fragment (Program F)
open C690.Interface (Admissible Typed Valuation)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C689
open C690.ValuationObstruction (program positive negative result positive_typed negative_has_no_result)
open C690.FiniteApplication (valuation)
open Yulang.I143.C689.BaseUnionCode (Mask mask)

def callInput : SymbolicEntry.Input 1 :=
  ⟨C690.Controls.send.table,C690.ValuationObstruction.applied⟩

theorem application_shape : C690.ResidualCoverage.Supported callInput.table callInput.ast := by
  exact .applied (s := ⟨0,0⟩) (r := ⟨71,0⟩) rfl rfl (.literal .bool)

theorem repaired_single_scheme : ∃ a ∈ (run program).results,
    a.Up positive result ∧ ¬ ∃ out, a.Up negative out := by
  obtain ⟨a,mem,principal⟩ := actual_family_principal (s := 1) callInput
    C690.ValuationObstruction.program_in_F application_shape
  exact ⟨a,mem,(principal positive result).mp positive_typed,
    fun ⟨out,wrong⟩ => negative_has_no_result out ((principal negative out).mpr wrong)⟩

theorem actual_positive_validation :
    (validate callInput (s := 1) (fun _ => mask [.bool]) (run program)).label = "checked" := rfl

theorem actual_negative_validation :
    (validate callInput (s := 1) (fun _ => mask [.int]) (run program)).label = "empty here" := rfl

def lexicalInput : SymbolicEntry.Input 1 := ⟨C690.Controls.send.table,.lam (.var 0)⟩
def lexical : Program 1 1 := .family lexicalInput

theorem lexical_inside : F lexical := by decide

theorem lexical_admissible : Admissible lexical := by
  simp [Admissible,lexical,lexicalInput,C690.Controls.send]

def identityWitness : Computation :=
  Yulang.I143.C679.LetEta.pure (Comp.arrow Common.model C690.ActualGap.unitValue C690.ActualGap.unitValue)

theorem lexical_typed (v : Valuation lexical) : Typed lexical v identityWitness :=
  (C690.BindingConstructors.identity_scheme _ [] _).mpr
    ⟨C690.ActualGap.unitValue,Yulang.I143.C679.LetEta.comp_refl _⟩

theorem lexical_actual_pending :
    run lexical = .deferred ⟨.family lexicalInput⟩ := rfl

theorem lexical_typed_pending (v : Valuation lexical) :
    ∃ p : Pending lexical, run lexical = .deferred p ∧ p.original.Holds v identityWitness :=
  ⟨⟨.family lexicalInput⟩,lexical_actual_pending,(pending_exact _ _ _).mpr (lexical_typed v)⟩

theorem fixed_exact_coverage_gap : ¬ FixedExactC691 := by
  intro h
  obtain ⟨a,mem,_⟩ := (h 1 1 lexical lexical_admissible lexical_inside positive identityWitness).mp (lexical_typed positive)
  change a ∈ (run lexical).results at mem
  rw [lexical_actual_pending] at mem
  exact List.not_mem_nil mem

theorem fixed_principal_coverage_gap : ¬ FixedPrincipalC691 := by
  intro h
  obtain ⟨a,mem,_⟩ := h 1 1 lexical lexical_admissible lexical_inside ⟨positive,identityWitness,lexical_typed positive⟩
  change a ∈ (run lexical).results at mem
  rw [lexical_actual_pending] at mem
  exact List.not_mem_nil mem

end Yulang.I144.C691.Boundary
