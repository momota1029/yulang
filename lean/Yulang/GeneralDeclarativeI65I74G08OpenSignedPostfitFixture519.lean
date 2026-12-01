import Yulang.GeneralDeclarativeI65I74G08OpenSignedBodyFixture519
import Yulang.GeneralDeclarativeI65I74G08PlainPostwriteFixture518
import Yulang.GeneralDeclarativeI65I74G07MatchRetainedRows509

set_option maxHeartbeats 41000000
set_option maxRecDepth 52000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open CommonNominalFullCarrier (Ty variant Subtype subtype_refl subtype_trans common_union_is_join)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open ResidualScope508 (appendExactRows509 appending_original_target_rows_keeps_all_old_constraints509)
open GeneralDeclarativeHead320 (Equation)

def electedOriginalSignedBody519 : LiteralG08Body518 signedOpenProblem519.old.state signedOpenProblem519.old.root :=
  ((signedOpenBodyReceipt519.bind fun r =>
    readOpenSignedElectedPlainBody519 signedOpenLedger519 signedOpenCandidateReader519 openLowerDefinedChecked519
      openLowerDefinedPositions519 openLowerDefinedRel519 r.1 onlyActualPlainTagVisit519 r.2).get (by decide +kernel)).2

def signedOpenFixedWrite519 : RetainedEquation signedOpenState519 :=
  ⟨literalPlainRequest518,electedOriginalSignedBody519.frame,⟨0,by decide +kernel⟩,
    electedOriginalSignedBody519.outputs ⟨0,by decide +kernel⟩⟩

theorem the_open_signed_body_appends_exactly_its_one_original_associated_type_row519 :
    electedOriginalSignedBody519.rows = [signedOpenFixedWrite519] := rfl

def trueOpenPayload519 : Ty := .union .exactEmpty (variant 99 (.base .str))

def openSignedTargetModel519 (target : Ty) : I72.Model :=
  {mergeFixtureModel517 with assignment := fun j =>
    (if j = 80 then target
     else if j = 10 then variant fixtureTag517 .exactEmpty
     else if j = 11 ∨ j = 12 then variant fixtureTag517 trueOpenPayload519
     else if j = 31 ∨ j = 32 then trueOpenPayload519
     else if j = 41 then variant 99 (.base .str)
     else .exactEmpty,Common.rowEmpty)}

theorem the_literal_open_source_does_not_preset_its_output_target_before_applying_its_write519 (target : Ty) :
    FitsFull signedOpenProblem519.state (openSignedTargetModel519 target) := by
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
    simp only [wholeFixtureRows517,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl <;> exact eqv_refl _
  · intro row member
    change row ∈ [] at member
    cases member
  · intro row member
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> rfl

theorem the_actual_signed_written_type_reads_the_whole_noninteger_center_not_the_lower_or_target519 (target : Ty) :
    signedOpenFixedWrite519.output.receipt.actualEquation (openSignedTargetModel519 target) =
      some (80,trueOpenPayload519) := by
  rw [← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509]
  have code : (ResidualScope508.decodeRowWrite509 signedOpenFixedWrite519).typedRhs =
      .node 0 [101,30,31,32] [] := by
    apply (ExplicitPick419.eq_wire419 _ _).mp
    decide +kernel
  have dest : (ResidualScope508.decodeRowWrite509 signedOpenFixedWrite519).target.target = 80 := by
    decide +kernel
  unfold ResidualScope508.actualWriteEquation509
  rw [code,dest]
  rfl

def signedOpenAfterWrite519 := appendExactRows509 signedOpenProblem519 electedOriginalSignedBody519.rows

theorem an_actual_original_open_signed_body_has_a_nonempty_postfit_for_its_unchanged_target519 :
    FitsFull signedOpenAfterWrite519.state (openSignedTargetModel519 trueOpenPayload519) := by
  apply (appending_original_target_rows_keeps_all_old_constraints509 ..).mpr
  refine ⟨the_literal_open_source_does_not_preset_its_output_target_before_applying_its_write519 _,?_⟩
  intro row member
  rw [the_open_signed_body_appends_exactly_its_one_original_associated_type_row519] at member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨trueOpenPayload519,the_actual_signed_written_type_reads_the_whole_noninteger_center_not_the_lower_or_target519 _,eqv_refl _⟩

private theorem exact_empty_is_not_an_integer_type519 : ¬ Subtype .exactEmpty (.base .int) := by
  intro wrong
  let e : CommonNominalFullDemand.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have no := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp (wrong 0)
    0 e (.base .int) (show CommonNominalFullDemand.ProbeAt Common.rowLe 0 e (.base .int) (.base .int) from rfl)
  change False at no
  exact no

theorem the_prewrite_int_target_no_longer_fits_the_same_literal_open_signed_write519 :
    ¬ FitsFull signedOpenAfterWrite519.state (openSignedTargetModel519 (.base .int)) := by
  intro fits
  have all := (appending_original_target_rows_keeps_all_old_constraints509 ..).mp fits
  obtain ⟨v,seen,relation⟩ := all.2 signedOpenFixedWrite519
    (by rw [the_open_signed_body_appends_exactly_its_one_original_associated_type_row519]; exact List.mem_cons_self)
  have same := congrArg Prod.snd (Option.some.inj (seen.symm.trans
    (the_actual_signed_written_type_reads_the_whole_noninteger_center_not_the_lower_or_target519 _)))
  change v = trueOpenPayload519 at same
  subst v
  have cannot : Subtype trueOpenPayload519 (.base .int) := relation.2
  have included : Subtype .exactEmpty trueOpenPayload519 :=
    ((common_union_is_join .exactEmpty (variant 99 (.base .str)) trueOpenPayload519).mp (subtype_refl _)).1
  exact exact_empty_is_not_an_integer_type519 (subtype_trans included cannot)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
