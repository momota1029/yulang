import Yulang.GeneralDeclarativeI65I74G21AuthoredRowCorrelationRepair539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality)

def separatorModelOnFactoredSource539 (s : State) (old : Model) : Model :=
  overwriteOnlyModelRows539 old (universalSeparatingRows539 (normalAtoms537 s))

theorem every_negatively_replayed_factored_source_has_an_explicit_refuting_old_model539
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires}
    (known : checkRowAwareTable539 s pos table wires = true) (frame : RowFactoredOriginal539 s)
    {before : Model} (fits : Fits s before) (root : Fin n)
    (replayed : ∃ (k : Nat) (w : Wire n k), replayFactoredSourceRows539 s pos table wires root w = some false) :
    Fits s (separatorModelOnFactoredSource539 s before) ∧
    ¬ ReturnsInInterpretedRows539 table (computedUniversalRowColors539 (normalAtoms537 s) table)
      (RowsOfOldModel539 (separatorModelOnFactoredSource539 s before)) root := by
  let chosen := separatorModelOnFactoredSource539 s before
  have back : Fits s chosen :=
    any_pure_row_solution_replaces_the_rows_of_an_old_fit_in_the_checked_frame539 frame fits _
      (one_row_assignment_simultaneously_realizes_every_nonforced_origin539 (normalAtoms537 s))
  have negative := (exact_factored_source_check_replays_a_uniform_positive_or_real_negative_with_a_known_old_fit539
    frame ⟨before,fits⟩ known root).2.mp replayed
  refine ⟨back,fun returnHere => ?_⟩
  have kind := authentic_row_aware_topology_preserves_every_child_kind539 known
  have exactColors := computed_universal_row_classes_are_exact_in_the_separating_assignment539 (normalAtoms537 s) table
  have edges := (when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
    kind exactColors root).mpr returnHere
  exact negative ((all_fit_quotient_return_exactly_means_one_actual_walk_for_all_old_fits539
    kind ⟨chosen,back,rfl⟩ root).mp edges)

theorem a_refuting_actual_old_fit_is_sufficient_for_the_negative_scoped_certificate539
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires}
    (known : checkRowAwareTable539 s pos table wires = true) (frame : RowFactoredOriginal539 s)
    {m : Model} (fit : Fits s m) (i : Fin n)
    (noReturn : ¬ ReturnsInInterpretedRows539 table (computedUniversalRowColors539 (normalAtoms537 s) table)
      (RowsOfOldModel539 m) i) :
    ∃ (k : Nat) (w : Wire n k), replayFactoredSourceRows539 s pos table wires i w = some false := by
  apply (exact_factored_source_check_replays_a_uniform_positive_or_real_negative_with_a_known_old_fit539
    frame ⟨m,fit⟩ known i).2.mpr
  rintro ⟨child,edge,last,walk,interpretation⟩
  exact noReturn ⟨child,edge,last,walk,interpretation m fit⟩

end Yulang.G21OriginalKind535
