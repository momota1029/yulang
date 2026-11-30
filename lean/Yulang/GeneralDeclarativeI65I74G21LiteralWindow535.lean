import Yulang.GeneralDeclarativeI65I74G21RigidComparisonBoundary535

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Yulang.G21OriginalKind535.Actual

open Fixture (layout table)
open GeneralDeclarativeI65 (Compare DeclaredComparison ModeWindow WindowMeaning Model Fits mode_window_sound)
open GeneralDeclarativeWitnessSparseIntervals357 (Compiled)
open CommonRecursiveNominalIntervals (Endpoint ContextWellFormed admitContext admit_context_exact)

def originalInput : OriginalKindInput withRows q ok :=
  (readOriginalKindInput withRows q ok).get (by decide +kernel)

def authoredComparison : Compiled env table false left right :=
  (GeneralDeclarativeWitnessSparseIntervals357.compile env table false left right).get (by decide +kernel)

private def intLeaf : Endpoint Nat := .ordinary (.base .int)

private theorem intOrdinary : intReflexivity ∈ withRows.current.ordinary.normal.ordinary := by
  decide +kernel

private def primitiveReflexive (context : Bool) :
    Compare withRows.current.ordinary table context intLeaf intLeaf :=
  .ordinary intOrdinary

def actualDeclaredComparison :
    DeclaredComparison withRows.current.environment withRows.current.ordinary table false left right where
  actualSource := authoredComparison.authority
  left := (admit_context_exact table false left).mp (by decide +kernel)
  right := (admit_context_exact table false right).mp (by decide +kernel)
  compared := .nominal (show table[9]? = some layout from rfl)
    (.cons (.covariantRow (show liveRow ∈ withRows.current.ordinary.normal.ordinary from List.mem_cons_self))
      (.cons (.unusedValue _ _)
        (.cons (.unusedRow _ _)
          (.cons (.invariantValue (primitiveReflexive _) (primitiveReflexive _)
            (primitiveReflexive _) (primitiveReflexive _)) .nil))))

/-- Original native endpoints, physically distinct roles and the
existing declared *comparison*. This is not the old literal-free DeepRead. -/
def originalMixedWindow : ModeWindow withRows originalInput.input originalInput.written where
  lower := originalInput.left
  upper := originalInput.right
  lo := originalInput.lowerSlot ▸ .direct
  hi := originalInput.upperSlot ▸ .direct
  lowerAuthored := List.mem_of_getElem? originalInput.lowerAt
  upperAuthored := List.mem_of_getElem? originalInput.upperAt
  name := 9
  arguments := [.var 6,.var 10,.var 11,.app 20 []]
  syntaxHead := rfl
  firstArgs := [Fixture.row 5,Fixture.val 11,Fixture.row 12,intArgument]
  lastArgs := [Fixture.row 7,Fixture.val 14,Fixture.row 15,intArgument]
  firstHead := rfl
  lastHead := rfl
  modeRead := actualDeclaredComparison

theorem exact_original_mixed_literal_window_in_every_fitted_model535
    (m : Model) (fit : Fits withRows m) :
    WindowMeaning originalMixedWindow m ∧
      m.nativeSyntax 1 = some left ∧ m.nativeSyntax 2 = some right := by
  exact ⟨mode_window_sound originalMixedWindow m fit,
    original_kind_input_reads_both_native_sides_in_every_model originalInput m fit⟩

theorem actual_mixed_literal_example_has_both_authority_and_a_fitting_model535 :
    checkOriginalInt withRows q ok selected = true ∧
      Fits withRows matching ∧ WindowMeaning originalMixedWindow matching ∧
      matching.nativeSyntax 3 = none := by
  obtain ⟨fit,positive,_⟩ := actual_compiler_obligations_fit_with_the_declared_row_order535
  exact ⟨positive,fit,(exact_original_mixed_literal_window_in_every_fitted_model535 matching fit).1,rfl⟩

end Yulang.G21OriginalKind535.Actual
