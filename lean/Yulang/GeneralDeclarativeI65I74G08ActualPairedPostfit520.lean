import Yulang.GeneralDeclarativeI65I74G08ActualPairedMixedReport520
import Yulang.GeneralDeclarativeI65I74G07MatchRetainedRows509

set_option maxHeartbeats 51000000
set_option maxRecDepth 52000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open CommonNominalFullCarrier (Ty)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open ResidualScope508 (appendExactRows509 appending_original_target_rows_keeps_all_old_constraints509)
open CandidateTape485

def acceptedInnerBody520 : LiteralG08Body518 pairedInnerState520 literalPlainRequest518 :=
  ((pairedInnerActualReceipt520.bind fun (coords,receipt) =>
    readReadyPairedPlainBody520 pairedInnerLedger520 (pairedInnerRequests520 false)
      pairedInnerChecked520 openLowerDefinedPositions519 openLowerDefinedRel519 coords
      pairedInnerWirePermit520 receipt).get (by decide +kernel)).2

def exactInnerOriginalRow520 : RetainedEquation pairedInnerState520 :=
  ⟨literalPlainRequest518,acceptedInnerBody520.frame,⟨0,by decide +kernel⟩,
    acceptedInnerBody520.outputs ⟨0,by decide +kernel⟩⟩

theorem the_real_nested_winner_has_its_exact_raw_and_associated_type_addresses520 :
    acceptedInnerBody520.rows = [exactInnerOriginalRow520] ∧
    (exactInnerOriginalRow520.occurrence,exactInnerOriginalRow520.declarationOrdinal,
      exactInnerOriginalRow520.outputOrdinal.val,exactInnerOriginalRow520.target) = ([710],1,0,80) := by
  exact ⟨rfl,by decide +kernel⟩

theorem the_same_model_fits_the_literal_postwrite_nested_report_nonvacuously520 :
    FitsFull (appendExactRows509 pairedInnerProblem520 acceptedInnerBody520.rows).state
      actualNestedClashModel520 := by
  apply (appending_original_target_rows_keeps_all_old_constraints509 ..).mpr
  refine ⟨(fits_iff_fitsFull_liftState pairedInnerState520 _).mp
    the_backed_nested_rival_boundary_also_has_an_actual_old_fitting_model520,?_⟩
  intro row occ
  rw [the_real_nested_winner_has_its_exact_raw_and_associated_type_addresses520.1] at occ
  obtain rfl := List.mem_singleton.mp occ
  refine ⟨.exactEmpty,?_,eqv_refl _⟩
  change exactInnerOriginalRow520.output.receipt.actualEquation actualNestedClashModel520 = some (80,.exactEmpty)
  rw [← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509
    actualNestedClashModel520 exactInnerOriginalRow520]
  have typed : (ResidualScope508.decodeRowWrite509 exactInnerOriginalRow520).typedRhs =
      .node 0 [101,30,31,32] [] := by
    apply (ExplicitPick419.eq_wire419 _ _).mp
    decide +kernel
  have target : (ResidualScope508.decodeRowWrite509 exactInnerOriginalRow520).target.target = 80 :=
    by decide +kernel
  unfold ResidualScope508.actualWriteEquation509
  rw [typed,target]
  rfl

theorem the_nested_fixture_keeps_its_exact_source_cell520 :
    OriginalRosterCell485 pairedInnerProblem520 1 (2,nestedRivalDecl520) :=
  (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)

theorem the_real_nested_rival_is_excluded_in_every_old_fit_not_merely_in_the_exhibited_model520
    (m : I72.Model) (fit : Fits pairedInnerProblem520.old.state m) :
    NoSupportedOriginalNamedCandidate520 pairedInnerProblem520 nestedRivalDecl520 2 := by
  let n := (produceReadyPairedNegative520 pairedInnerLedger520 the_nested_fixture_keeps_its_exact_source_cell520
    ).get (by decide +kernel)
  exact every_ready_paired_negative_refutes_the_same_visible_named_candidate_in_every_old_fit520 n m fit

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
