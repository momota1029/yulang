import Yulang.GeneralDeclarativeI65I74G09SiblingEpoch523
import Yulang.GeneralDeclarativeI65I74G07CatalogueFixture509
import Yulang.GeneralDeclarativeI65I74G07RetainedTwin509

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
open ResidualScope508.Counterexample509
open CommonNominalFullCarrier (Ty)

private def c509Scope523 (q : I72.Request) : FullProblem :=
  ⟨problem509.state,q⟩

private def c509WrongRequest523 : I72.Request :=
  ⟨child509.occurrence,{child509.demand with outputs := [⟨76,89⟩]}⟩

private def c509Read523 (q : I72.Request) : ReadActualEvents509 (c509Scope523 q) :=
  readOriginalEventTable509 [⟨root509,parentEvent509,
    ⟨selectedParent509.tape,selectedParent509.picked,selectedParent509.origin,
     selectedParent509.ordinal,selectedParent509.head,selectedParent509.node,selectedParent509.safeRaw⟩⟩]

/-- This is the literal C509 where child. Reading its actual parent while
asking for any other focus, slot, or unlisted child does not produce a pass. -/
theorem the_old_literal_parent_replays_only_for_its_actual_where_child523 :
    (readG09SiblingRows523 (c509Read523 child509) root509 0 0 .nil).isSome = true ∧
    (readG09SiblingRows523 (c509Read523 child509) root509 0 1 .nil).isSome = false ∧
    (readG09SiblingRows523 (c509Read523 child509) root509 1 0 .nil).isSome = false ∧
    (readG09SiblingRows523 (c509Read523 c509WrongRequest523) root509 0 0 .nil).isSome = false ∧
    (readG09SiblingRows523 (c509Read523 child509) root509 0 0 (.cons (.node 0 .nil) .nil)).isSome = false := by
  decide +kernel

private def actualRows523 : List (RetainedEquation problem509.state.base) :=
  originalTreeRows509 selectedTree509

/-- The genuine C509 selected tree writes once. The repeat at the same
physical batch is a no-op even though its output is present, not empty. -/
theorem a_real_c509_write_keeps_a_file_end_pass_provisional_until_materialized523 :
    (novelG09Rows523 problem509 actualRows523).length = 1 ∧
    g09EpochFromRetainedRows523 problem509 true actualRows523 = .provisional ∧
    g09EpochFromRetainedRows523 (applyNovelG09Rows523 problem509 actualRows523) true actualRows523 = .stableFileEnd ∧
    g09EpochFromRetainedRows523 (applyNovelG09Rows523 problem509 actualRows523) false actualRows523 = .provisional := by
  decide +kernel

theorem the_genuine_g09_pass_removes_the_old_str_counterfit_by_the_actual_c509_write523 :
    FitsFull problem509.state (model509 .str) ∧
    ¬ FitsFull (applyNovelG09Rows523 problem509 actualRows523).state (model509 .str) ∧
    FitsFull (applyNovelG09Rows523 problem509 actualRows523).state (model509 .int) := by
  have same : applyNovelG09Rows523 problem509 actualRows523 = twin509 := by
    change (appendExactRows509 problem509 (novelG09Rows523 problem509 actualRows523)) = _
    have h : novelG09Rows523 problem509 actualRows523 = [authoredFixedRow509] := by
      rw [actualRows523,that_exact_tree_writes_one_original_b6_row509]
      rfl
    rw [h]
    rfl
  rw [same]
  exact ⟨both_target_assignments_fit_the_full_snapshot_with_no_retention509 .str,
    the_str_countermodel_no_longer_fits_after_its_original_row_is_written509,
    the_int_twin_model_really_fits_after_materialization509⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
