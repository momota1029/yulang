import Yulang.GeneralDeclarativeI65I74G21SourceRowCalculator539

set_option maxHeartbeats 18000000
set_option maxRecDepth 22000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (Fits)
open PresenceNormalForm (Atom)

theorem row_calculator_result_reflects_both_sides_of_full_fit_equality_for_the_original_fixture539
    {rows : List (Atom Nat)} {a b : OriginalRowSite539 2} {bit : Bool}
    (ran : computeSourceNamedRowEquality539 (stateWithOriginalRows539 rows) positions537 a b = some bit) :
    (bit = true ↔ ∀ m, Fits (stateWithOriginalRows539 rows) m → (m.assignment a.name).2 = (m.assignment b.name).2) := by
  unfold computeSourceNamedRowEquality539 at ran
  split at ran
  · rename_i allowed
    have pureGuard := (Bool.and_eq_true_iff.mp allowed).2
    have pure : PureAuthoredAtoms539 rows := (unary_guard_accepts_exactly_complete_input_shape539 _).mp pureGuard
    have same : computeRowEqs539 rows (.named a.name) (.named b.name) = bit := Option.some.inj ran
    rw [←same]
    refine Iff.trans ?_ (actual_mixed_fixture_all_model_row_equality_is_exactly_the_two_directed_entailments539
      pure (.named a.name) (.named b.name)).symm
    simp [computeRowEqs539,row_worklist_inclusion_computes_the_exact_unary_row_consequence539]
  · cases ran

theorem source_worklist_distinguishes_exact_true_false_and_unreadable_cases539 :
    computeSourceNamedRowEquality539 nominalWithEqualRows539 positions537 originalEffect539 otherEffect539 = some true ∧
    computeSourceNamedRowEquality539 (stateWithOriginalRows539 oneWayOriginalRows539)
      positions537 originalEffect539 otherEffect539 = some false ∧
    computeSourceNamedRowEquality539 nominalWithEqualRows539 positions537
      sameNumberValue539 otherEffect539 = none ∧
    computeSourceNamedRowEquality539 (stateWithOriginalRows539
      [.rowLe (.join (.var 5) (.var 12)) .empty]) positions537 originalEffect539 otherEffect539 = none := by
  decide +kernel

theorem forced_empty_rows_compare_equal_without_a_written_path_between_the_names539 :
    computeRowReach539 (normalAtoms537 recursiveState537) (.named 5) (.named 12) = false ∧
    computeSourceNamedRowEquality539 recursiveState537 positions537 originalEffect539 otherEffect539 = some true := by
  decide +kernel

end Yulang.G21OriginalKind535.Actual.Cyclic537
