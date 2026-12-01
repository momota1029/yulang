import Yulang.GeneralDeclarativeI65I74G08ActualGuardedBody520
import Yulang.GeneralDeclarativeI65I74G08OpenSignedPostfitFixture519
import Yulang.GeneralDeclarativeI65I74G08GuardedOriginalModels520

set_option maxHeartbeats 52000000
set_option maxRecDepth 53000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open CommonNominalFullCarrier (Ty Subtype variant subtype_refl subtype_trans common_union_is_join)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open ResidualScope508 (appendExactRows509 appending_original_target_rows_keeps_all_old_constraints509)
open CandidateTape485

def electedMixedLiteralBody520 : LiteralG08Body518 outerMixedState520 literalPlainRequest518 :=
  ((actualOuterMixedReceipt520.bind fun (coords,receipt) =>
    readGuardedOpenPlainBody520 outerMixedLedger520 (outerMixedCandidatePacket520 (some exactOuterWire520))
      outerMixedChecked520 openLowerDefinedPositions519 openLowerDefinedRel519 coords outerPermission520 receipt
    ).get (by decide +kernel)).2

def guardedMixedOriginalWrite520 : RetainedEquation outerMixedState520 :=
  ⟨literalPlainRequest518,electedMixedLiteralBody520.frame,⟨0,by decide +kernel⟩,
    electedMixedLiteralBody520.outputs ⟨0,by decide +kernel⟩⟩

theorem the_mixed_literal_body_really_appends_exactly_one_original_typed_row520 :
    electedMixedLiteralBody520.rows = [guardedMixedOriginalWrite520] := rfl

def guardedMixedAfter520 := appendExactRows509 outerMixedProblem520 electedMixedLiteralBody520.rows

theorem the_mixed_rival_fixture_has_an_actual_old_fit_for_every_prewrite_target520 (target : Ty) :
    FitsFull outerMixedProblem520.state (openSignedTargetModel519 target) :=
  (fits_iff_fitsFull_liftState outerMixedState520 _).mp
    (the_literal_open_source_does_not_preset_its_output_target_before_applying_its_write519 target).1

theorem the_actual_rival_really_has_no_legacy_or_whole_plain_match_in_this_fitting_source520 (target : Ty) :
    NoSupportedOriginalNamedCandidate520 outerMixedProblem520 outerRivalDecl520 2 := by
  let r := (readGuardedOuterRival520 outerMixedLedger520 1 2 outerRivalDecl520 exactOuterWire520).get
    (by decide +kernel)
  have seat : OriginalRosterCell485 outerMixedProblem520 1 (2,outerRivalDecl520) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  have fit := (the_mixed_rival_fixture_has_an_actual_old_fit_for_every_prewrite_target520 target).1
  exact ⟨a_guarded_outer_rival_excludes_also_the_exact_legacy_named_joined_lane520 seat r _ fit,
    (guarded_true_outer_rival_excludes_both_legacy_and_new_whole_plain_in_every_old_fit520 seat r _ fit).2⟩

theorem an_actual_guarded_winner_writes_the_whole_nonpoint_center_at_the_original_name520 (target : Ty) :
    guardedMixedOriginalWrite520.output.receipt.actualEquation (openSignedTargetModel519 target) =
      some (80,trueOpenPayload519) := by
  rw [← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509]
  have actual : (ResidualScope508.decodeRowWrite509 guardedMixedOriginalWrite520).typedRhs =
      .node 0 [101,30,31,32] [] := by
    apply (ExplicitPick419.eq_wire419 _ _).mp
    decide +kernel
  have dst : (ResidualScope508.decodeRowWrite509 guardedMixedOriginalWrite520).target.target = 80 :=
    by decide +kernel
  unfold ResidualScope508.actualWriteEquation509
  rw [actual,dst]
  rfl

theorem the_mixed_guarded_fixture_has_a_real_postfit_and_keeps_all_input_coordinates520 :
    FitsFull guardedMixedAfter520.state (openSignedTargetModel519 trueOpenPayload519) ∧
    (guardedMixedOriginalWrite520.occurrence,guardedMixedOriginalWrite520.declarationOrdinal,
      guardedMixedOriginalWrite520.outputOrdinal.val,guardedMixedOriginalWrite520.target) = ([710],1,0,80) := by
  refine ⟨?_,by decide +kernel⟩
  apply (appending_original_target_rows_keeps_all_old_constraints509 ..).mpr
  refine ⟨the_mixed_rival_fixture_has_an_actual_old_fit_for_every_prewrite_target520 _,?_⟩
  intro row here
  rw [the_mixed_literal_body_really_appends_exactly_one_original_typed_row520] at here
  obtain rfl := List.mem_singleton.mp here
  exact ⟨trueOpenPayload519,an_actual_guarded_winner_writes_the_whole_nonpoint_center_at_the_original_name520 _,
    eqv_refl _⟩

private theorem the_exact_empty_arm_does_not_subtype_int520 : ¬ Subtype .exactEmpty (.base .int) := by
  intro h
  let e : CommonNominalFullDemand.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have impossible := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp (h 0)
    0 e (.base .int) (show CommonNominalFullDemand.ProbeAt Common.rowLe 0 e (.base .int) (.base .int) from rfl)
  change False at impossible
  exact impossible

theorem the_same_prewriting_int_model_is_ruled_out_only_by_the_literal_mixed_write520 :
    FitsFull outerMixedProblem520.state (openSignedTargetModel519 (.base .int)) ∧
    ¬ FitsFull guardedMixedAfter520.state (openSignedTargetModel519 (.base .int)) := by
  refine ⟨the_mixed_rival_fixture_has_an_actual_old_fit_for_every_prewrite_target520 _,?_⟩
  intro fit
  have constraints := (appending_original_target_rows_keeps_all_old_constraints509 ..).mp fit
  obtain ⟨v,write,rel⟩ := constraints.2 guardedMixedOriginalWrite520 (by
    rw [the_mixed_literal_body_really_appends_exactly_one_original_typed_row520]; exact List.mem_cons_self)
  have eq := congrArg Prod.snd (Option.some.inj (write.symm.trans
    (an_actual_guarded_winner_writes_the_whole_nonpoint_center_at_the_original_name520 _)))
  change v = trueOpenPayload519 at eq
  subst v
  have below : Subtype trueOpenPayload519 (.base .int) := rel.2
  have included : Subtype .exactEmpty trueOpenPayload519 :=
    ((common_union_is_join .exactEmpty (variant 99 (.base .str)) trueOpenPayload519).mp (subtype_refl _)).1
  exact the_exact_empty_arm_does_not_subtype_int520 (subtype_trans included below)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
