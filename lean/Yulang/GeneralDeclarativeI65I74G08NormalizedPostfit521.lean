import Yulang.GeneralDeclarativeI65I74G08NormalizedActualBody521
import Yulang.GeneralDeclarativeI65I74G07MatchRetainedRows509

set_option maxHeartbeats 52000000
set_option maxRecDepth 51000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open ResidualScope508 (appendExactRows509 appending_original_target_rows_keeps_all_old_constraints509)
open CommonNominalFullCarrier (Ty Subtype subtype_refl subtype_trans common_union_is_join)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def normalizedReadBody521 : LiteralG08Body518 normalizedBodyState521 literalPlainRequest518 :=
  ((readBodyFromFrozenGroups521 (normalizedBodyLedger521 true) normalizedParentFrame521
    outer_mixed_plain_ready_at_its_actual_raw_slot520.identified 0 normalizedGroupPackets521).get
    (by decide +kernel)).body

def normalizedPhysicalWrite521 : RetainedEquation normalizedBodyState521 :=
  ⟨literalPlainRequest518,normalizedReadBody521.frame,⟨0,by decide +kernel⟩,
    normalizedReadBody521.outputs ⟨0,by decide +kernel⟩⟩

theorem normalized_whole_body_still_materializes_exactly_one_original_B6_row521 :
    normalizedReadBody521.rows = [normalizedPhysicalWrite521] := rfl

def normalizedTargetModel521 (target : Ty) : I72.Model :=
  {mergeFixtureModel517 with assignment := fun n =>
    if n = 80 then (target,Common.rowEmpty) else mergeFixtureAssignment517 n}

theorem all_target_values_are_possible_in_the_same_normalized_state_before_the_original_write521 (target : Ty) :
    FitsFull normalizedBodyProblem521.state (normalizedTargetModel521 target) := by
  apply (fits_iff_fitsFull_liftState normalizedBodyState521 _).mp
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row mem
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem
    cases mem
  · intro row mem
    change row ∈ [] at mem
    cases mem
  · intro row mem
    change row ∈ normalizedPlainRows521 at mem
    simp only [normalizedPlainRows521,wholeFixtureRows517,List.take_succ_cons,List.take_zero,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact eqv_refl _
  · intro row mem
    change row ∈ [] at mem
    cases mem
  · intro row mem
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rfl

theorem the_literal_normalized_write_reads_its_real_center_not_its_target_before_writing521 (target : Ty) :
    normalizedPhysicalWrite521.output.receipt.actualEquation (normalizedTargetModel521 target) =
      some (80,fixtureWholeTy517) := by
  rw [← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509]
  have wire : (ResidualScope508.decodeRowWrite509 normalizedPhysicalWrite521).typedRhs =
      .node 0 [101,30,31,32] [] := by
    apply (ExplicitPick419.eq_wire419 _ _).mp
    decide +kernel
  have endAt : (ResidualScope508.decodeRowWrite509 normalizedPhysicalWrite521).target.target = 80 :=
    by decide +kernel
  unfold ResidualScope508.actualWriteEquation509
  rw [wire,endAt]
  rfl

def normalizedAfterWrite521 :=
  appendExactRows509 normalizedBodyProblem521 normalizedReadBody521.rows

theorem normalized_fixture_has_an_actual_postfit_with_its_original_noninteger_center521 :
    FitsFull normalizedAfterWrite521.state (normalizedTargetModel521 fixtureWholeTy517) := by
  apply (appending_original_target_rows_keeps_all_old_constraints509 ..).mpr
  refine ⟨all_target_values_are_possible_in_the_same_normalized_state_before_the_original_write521 _,?_⟩
  intro row member
  rw [normalized_whole_body_still_materializes_exactly_one_original_B6_row521] at member
  obtain rfl := List.mem_singleton.mp member
  change ∃ ty, normalizedPhysicalWrite521.output.receipt.actualEquation (normalizedTargetModel521 fixtureWholeTy517) =
    some (normalizedPhysicalWrite521.target,ty) ∧
      CommonNominalFullCarrier.Equivalent
        ((normalizedTargetModel521 fixtureWholeTy517).assignment normalizedPhysicalWrite521.target).1 ty
  exact ⟨fixtureWholeTy517,
    the_literal_normalized_write_reads_its_real_center_not_its_target_before_writing521 _,eqv_refl _⟩

private theorem str_is_not_a_subtype_of_int521 : ¬ Subtype (.base .str) (.base .int) := by
  intro wrong
  let env : CommonNominalFullDemand.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have absurd := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp (wrong 0)
    0 env (.base .int) (show CommonNominalFullDemand.ProbeAt Common.rowLe 0 env (.base .int) (.base .int) from rfl)
  change Inference.Base.str = .int at absurd
  cases absurd

theorem the_old_int_target_is_ruled_out_only_after_adding_the_same_normalized_literal_row521 :
    FitsFull normalizedBodyProblem521.state (normalizedTargetModel521 (.base .int)) ∧
    ¬ FitsFull normalizedAfterWrite521.state (normalizedTargetModel521 (.base .int)) := by
  refine ⟨all_target_values_are_possible_in_the_same_normalized_state_before_the_original_write521 _,?_⟩
  intro fit
  have full := (appending_original_target_rows_keeps_all_old_constraints509 ..).mp fit
  have member : normalizedPhysicalWrite521 ∈ normalizedReadBody521.rows := by
    rw [normalized_whole_body_still_materializes_exactly_one_original_B6_row521]
    exact List.mem_cons_self
  obtain ⟨v,read,relation⟩ := full.2 normalizedPhysicalWrite521 member
  have exact := congrArg Prod.snd (Option.some.inj
    (read.symm.trans (the_literal_normalized_write_reads_its_real_center_not_its_target_before_writing521 _)))
  change v = fixtureWholeTy517 at exact
  subst v
  have below : Subtype fixtureWholeTy517 (.base .int) := relation.2
  have incl := ((common_union_is_join fixtureFirstTy517 fixtureSecondTy517 fixtureWholeTy517).mp (subtype_refl _)).1
  exact str_is_not_a_subtype_of_int521 (subtype_trans incl below)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
