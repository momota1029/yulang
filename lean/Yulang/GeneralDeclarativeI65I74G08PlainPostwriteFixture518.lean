import Yulang.GeneralDeclarativeI65I74G08LiteralWhereFixture518
import Yulang.GeneralDeclarativeI65I74G07FrozenCounterexample509
import Yulang.GeneralDeclarativeI65I74G07MatchRetainedRows509

set_option maxHeartbeats 30000000
set_option maxRecDepth 45000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open RetainedFull445 (liftProblem)
open ResidualScope508 (appendExactRows509 appending_original_target_rows_keeps_all_old_constraints509)
open CommonNominalFullCarrier (Ty Subtype Equivalent variant subtype_refl subtype_trans common_union_is_join)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def namedPlainWrittenBody518 : LiteralG08Body518 literalPlainState518 literalPlainRequest518 :=
  literalPlainRead518.get (by decide +kernel)

def solePlainWriteRow518 : RetainedEquation literalPlainState518 :=
  ⟨literalPlainRequest518,namedPlainWrittenBody518.frame,⟨0,by decide +kernel⟩,
    namedPlainWrittenBody518.outputs ⟨0,by decide +kernel⟩⟩

theorem one_plain_output_really_materializes_exactly_one_original_row518 :
    namedPlainWrittenBody518.rows = [solePlainWriteRow518] := rfl

def plainWrittenProblem518 :=
  appendExactRows509 literalPlainProblem518 namedPlainWrittenBody518.rows

def plainTargetModel518 (v : Ty) : I72.Model :=
  {mergeFixtureModel517 with assignment := fun i =>
    if i = 80 then (v,Common.rowEmpty) else mergeFixtureAssignment517 i}

theorem both_target_values_fit_before_the_exact_typed_plain_row_is_written518 (v : Ty) :
    FitsFull literalPlainProblem518.state (plainTargetModel518 v) := by
  apply (fits_iff_fitsFull_liftState _ _).mp
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row h
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at h
    cases h
  · intro row h
    change row ∈ ([] : List (Nat × Nat)) at h
    cases h
  · intro row h
    change row ∈ wholeFixtureRows517 at h
    simp only [wholeFixtureRows517,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> exact eqv_refl _
  · intro row h
    change row ∈ [] at h
    cases h
  · intro row h
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rfl

theorem old_B6_really_reads_the_whole_postmerge_payload_not_the_previous_target_value518 (v : Ty) :
    solePlainWriteRow518.output.receipt.actualEquation (plainTargetModel518 v) =
      some (80,fixtureWholeTy517) := by
  rw [← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509]
  have data : (ResidualScope508.decodeRowWrite509 solePlainWriteRow518).typedRhs =
      .node 0 [101,30,31,32] [] ∧
      (ResidualScope508.decodeRowWrite509 solePlainWriteRow518).target.target = 80 := by
    constructor
    · apply (ExplicitPick419.eq_wire419 _ _).mp
      decide +kernel
    · decide +kernel
  unfold ResidualScope508.actualWriteEquation509
  rw [data.1,data.2]
  rfl

theorem the_actual_whole_merge_target_is_nonempty_in_the_postwrite_models518 :
    FitsFull plainWrittenProblem518.state (plainTargetModel518 fixtureWholeTy517) := by
  apply (appending_original_target_rows_keeps_all_old_constraints509 ..).mpr
  refine ⟨both_target_values_fit_before_the_exact_typed_plain_row_is_written518 _,?_⟩
  intro row h
  rw [one_plain_output_really_materializes_exactly_one_original_row518] at h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨fixtureWholeTy517,old_B6_really_reads_the_whole_postmerge_payload_not_the_previous_target_value518 _,
    eqv_refl _⟩

private theorem str_not_a_subtype_of_int518 : ¬ Subtype (.base .str) (.base .int) := by
  intro wrong
  let e : CommonNominalFullDemand.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have x := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp (wrong 0)
    0 e (.base .int) (show CommonNominalFullDemand.ProbeAt Common.rowLe 0 e (.base .int) (.base .int) from rfl)
  change Inference.Base.str = .int at x
  cases x

theorem wrong_prewriting_int_target_no_longer_fits_the_same_whole_merge_write518 :
    ¬ FitsFull plainWrittenProblem518.state (plainTargetModel518 (.base .int)) := by
  intro fit
  have all := (appending_original_target_rows_keeps_all_old_constraints509 ..).mp fit
  obtain ⟨v,read,equiv⟩ := all.2 solePlainWriteRow518
    (by rw [one_plain_output_really_materializes_exactly_one_original_row518]; exact List.mem_cons_self)
  have same := congrArg Prod.snd (Option.some.inj
    (read.symm.trans (old_B6_really_reads_the_whole_postmerge_payload_not_the_previous_target_value518 _)))
  change v = fixtureWholeTy517 at same
  subst v
  have closed : Subtype fixtureWholeTy517 (.base .int) := equiv.2
  have included : Subtype (.base .str) fixtureWholeTy517 :=
    ((common_union_is_join fixtureFirstTy517 fixtureSecondTy517 fixtureWholeTy517).mp (subtype_refl _)).1
  exact str_not_a_subtype_of_int518 (subtype_trans included closed)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
