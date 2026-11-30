import Yulang.GeneralDeclarativeI65I74G21ActualOriginal535
import Yulang.GeneralDeclarativeWitnessFullIntervals357

set_option maxHeartbeats 3000000

namespace Yulang.G21OriginalKind535.Actual
open Fixture (table complete)
open PresenceNormalForm (Atom)
open CommonRecursiveNominalIntervals (compileInContext ContextWellFormed result_some)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives compiled_full_exact)
open GeneralDeclarativeI65 (Model State Fits)
open CommonNominalFullCarrier (subtype_refl)

def liveRow : Atom Nat := .rowLe (.var 5) (.var 7)
def intReflexivity : Atom Nat := .tyLe (.base .int) (.base .int)
def emitted := liveRow :: List.replicate 4 intReflexivity

theorem actual_mixed_compiler_preserves_one_row_and_four_int_obligations535 :
    compileInContext table false left right = some emitted := by decide +kernel

theorem independent_live_row_order_is_required_despite_site_acceptance535 :
    checkOriginalInt s q ok selected = true ∧ Fits s literalModel ∧
    ¬ (ContextWellFormed table false left ∧ ContextWellFormed table false right ∧
      ContextDerives table literalModel.assignment false left right) := by
  refine ⟨real_mixed_input_uses_actual_roster_and_distinct_originals535.2.2,
    fitted_actual_originals_without_native_center535.1,?_⟩
  intro fully
  have h := (compiled_full_exact table literalModel.assignment false left right).mpr fully
  rw [actual_mixed_compiler_preserves_one_row_and_four_int_obligations535,result_some] at h
  have live := h liveRow List.mem_cons_self
  change Common.rowLe effect Common.rowEmpty at live
  exact live (56,[1,-2]) rfl

def matching : Model := {literalModel with assignment := fun i =>
  if i = 5 || i = 7 then (.base .int,effect) else (.bottom,Common.rowEmpty)}

def withRows : State := {s with current := {s.current with ordinary :=
  {s.current.ordinary with normal := ⟨emitted,[]⟩}}}

theorem actual_compiler_obligations_fit_with_the_declared_row_order535 :
    Fits withRows matching ∧ checkOriginalInt withRows q ok selected = true ∧
    ContextWellFormed table false left ∧ ContextWellFormed table false right ∧
    ContextDerives table matching.assignment false left right := by
  have holds : ∀ a ∈ emitted, a.Holds CommonNominalFullCarrier.model matching.assignment := by
    intro a h
    rcases List.mem_cons.mp h with eq|other
    · subst a
      change Common.rowLe effect effect
      exact fun _ x => x
    · have eq := List.eq_of_mem_replicate other
      subst a
      exact subtype_refl _
  refine ⟨?_,by decide +kernel,?_⟩
  · refine ⟨⟨⟨⟨holds,?_⟩,?_⟩,?_⟩,?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
    · exact fitted_actual_originals_without_native_center535.1.2
  · apply (compiled_full_exact table matching.assignment false left right).mp
    rw [actual_mixed_compiler_preserves_one_row_and_four_int_obligations535,result_some]
    exact holds

end Yulang.G21OriginalKind535.Actual
