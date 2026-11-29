import Yulang.GeneralDeclarativeI65I74G10ActualFrameEmission524
import Yulang.GeneralDeclarativeI65I74G10ModelSeparation524
import Yulang.GeneralDeclarativeI65I74G08ActualGuardedPostfit520

set_option maxHeartbeats 62000000
set_option maxRecDepth 55000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open WholeMerge517 WholeMerge517.Fixture
open CommonNominalFullCarrier (Ty Subtype variant subtype_refl subtype_trans common_union_is_join)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open CandidateTape485
open ResidualScope508 (appendExactRows509 appending_original_target_rows_keeps_all_old_constraints509)

def chosenMultiBody524 : LiteralG08Body518 multiSourceState524 literalPlainRequest518 :=
  ((do
    let (coords,receipt) ← produceOpenSignedReceipt519 multiSourceProblem524 multiGuardedChecked524
      openLowerDefinedPositions519 openLowerDefinedRel519 outerPermission520
    readSignedG10PlainBody524 (multiSourceReader524 none) multiGuardedChecked524
      openLowerDefinedPositions519 openLowerDefinedRel519 coords outerPermission520 receipt
    ).get (by decide +kernel)).2.body

def originalMultiWrite524 : RetainedEquation multiSourceState524 :=
  ⟨literalPlainRequest518,chosenMultiBody524.frame,⟨0,by decide +kernel⟩,
    chosenMultiBody524.outputs ⟨0,by decide +kernel⟩⟩

theorem the_literal_G10_body_really_writes_exactly_one_new_original_row524 :
    chosenMultiBody524.rows = [originalMultiWrite524] := rfl

def multiAfter524 := appendExactRows509 multiSourceProblem524 chosenMultiBody524.rows

theorem the_real_multi_rival_source_has_a_prewrite_fit_for_each_output_target524 (target : Ty) :
    FitsFull multiSourceProblem524.state (openSignedTargetModel519 target) := by
  apply (fits_iff_fitsFull_liftState _ _).mp
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row member
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at member
    cases member
  · intro row member
    change row ∈ ([] : List (Nat × Nat)) at member
    cases member
  · intro row member
    change row ∈ wholeFixtureRows517 ++ [⟨30,.primitive .exactEmpty []⟩] at member
    simp only [wholeFixtureRows517,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl <;> exact eqv_refl _
  · intro row member
    change row ∈ [] at member
    cases member
  · intro row member
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> rfl

theorem both_real_original_rivals_fail_all_supported_positive_lanes_in_a_nonvacuous_model524 (target : Ty) :
    NoSupportedG10Positive524 multiGuardedLedger524 0 1 outerRivalDecl520 ∧
    NoSupportedG10Positive524 multiGuardedLedger524 2 3 extraGuardedRival524 := by
  have yes : electOriginalSeat524 (multiGuardedReader524 none) (some (.allSafe [1,2,3])) =
      some ⟨1,2,81⟩ := by decide +kernel
  have fit : Fits multiGuardedProblem524.old.state (openSignedTargetModel519 target) :=
    (the_real_multi_rival_source_has_a_prewrite_fit_for_each_output_target524 target).1
  have first : OriginalRosterCell485 multiGuardedProblem524 0 (1,outerRivalDecl520) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  have last : OriginalRosterCell485 multiGuardedProblem524 2 (3,extraGuardedRival524) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  exact ⟨all_other_original_visible_seats_of_a_g10_winner_are_actual_model_sound_misses524
      yes 0 1 _ first (by decide) _ fit,
    all_other_original_visible_seats_of_a_g10_winner_are_actual_model_sound_misses524
      yes 2 3 _ last (by decide) _ fit⟩

theorem the_elected_g10_row_denotes_the_whole_original_nonpoint_capture524 (target : Ty) :
    originalMultiWrite524.output.receipt.actualEquation (openSignedTargetModel519 target) =
      some (80,trueOpenPayload519) := by
  rw [← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509]
  have code : (ResidualScope508.decodeRowWrite509 originalMultiWrite524).typedRhs =
      .node 0 [101,30,31,32] [] := by
    apply (ExplicitPick419.eq_wire419 _ _).mp
    decide +kernel
  have dst : (ResidualScope508.decodeRowWrite509 originalMultiWrite524).target.target = 80 :=
    by decide +kernel
  unfold ResidualScope508.actualWriteEquation509
  rw [code,dst]
  rfl

theorem the_g10_same_literal_output_has_a_real_postfit_at_its_exact_physical_address524 :
    FitsFull multiAfter524.state (openSignedTargetModel519 trueOpenPayload519) ∧
    (originalMultiWrite524.occurrence,originalMultiWrite524.declarationOrdinal,
      originalMultiWrite524.outputOrdinal.val,originalMultiWrite524.target) = ([710],2,0,80) := by
  refine ⟨?_,by decide +kernel⟩
  apply (appending_original_target_rows_keeps_all_old_constraints509 ..).mpr
  refine ⟨the_real_multi_rival_source_has_a_prewrite_fit_for_each_output_target524 _,?_⟩
  intro row member
  rw [the_literal_G10_body_really_writes_exactly_one_new_original_row524] at member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨trueOpenPayload519,the_elected_g10_row_denotes_the_whole_original_nonpoint_capture524 _,eqv_refl _⟩

private theorem g10_an_empty_arm_is_not_int524 : ¬ Subtype .exactEmpty (.base .int) := by
  intro h
  let e : CommonNominalFullDemand.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have impossible := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp (h 0)
    0 e (.base .int) (show CommonNominalFullDemand.ProbeAt Common.rowLe 0 e (.base .int) (.base .int) from rfl)
  change False at impossible
  exact impossible

theorem the_same_int_prefit_is_removed_only_after_the_original_g10_body_output_is_applied524 :
    FitsFull multiSourceProblem524.state (openSignedTargetModel519 (.base .int)) ∧
    ¬ FitsFull multiAfter524.state (openSignedTargetModel519 (.base .int)) := by
  refine ⟨the_real_multi_rival_source_has_a_prewrite_fit_for_each_output_target524 _,?_⟩
  intro fit
  have constraints := (appending_original_target_rows_keeps_all_old_constraints509 ..).mp fit
  obtain ⟨v,actual,rel⟩ := constraints.2 originalMultiWrite524 (by
    rw [the_literal_G10_body_really_writes_exactly_one_new_original_row524]; exact List.mem_cons_self)
  have eq := congrArg Prod.snd (Option.some.inj (actual.symm.trans
    (the_elected_g10_row_denotes_the_whole_original_nonpoint_capture524 _)))
  change v = trueOpenPayload519 at eq
  subst v
  have below : Subtype trueOpenPayload519 (.base .int) := rel.2
  have included : Subtype .exactEmpty trueOpenPayload519 :=
    ((common_union_is_join .exactEmpty (variant 99 (.base .str)) trueOpenPayload519).mp (subtype_refl _)).1
  exact g10_an_empty_arm_is_not_int524 (subtype_trans included below)

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
