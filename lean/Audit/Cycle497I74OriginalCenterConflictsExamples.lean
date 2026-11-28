import Yulang.GeneralDeclarativeI65I74OriginalCenterConflicts497
import Yulang.GeneralDeclarativeI65I74OriginalOriginSpans497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarativeI65 (Origin DeepHead)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open GeneralDeclarativeLowerKnown321 (Knows knows_row)
open CommonNominalFullCarrier (Ty Subtype subtype_refl record pair)
open CommonNominalFullDemand (ProbeAt ProbeStep MaskedProbeStep producerLe_iff_probe)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeWhere319 (Capture)
open RetainedFull445 (liftProblem)
open CandidateTape485 (OriginalRosterCell485)

def pointClaim497 : RawTailCandidateClaim493 := ⟨0,0,9,8,66⟩
def sourceCenter497 : OriginalWhereCenter497 := ⟨⟨0,0,0⟩,⟨0,20,1,2⟩⟩
def exactPairReceipt497 : OriginalCenterConflict497 :=
  ⟨sourceCenter497,pointClaim497,⟨⟨1,pairPayload⟩,.pair⟩⟩

theorem positive_typed_conflict_needs_the_real_owner_not_a_full_int_span497 :
    (originalWhereSpans497 pairProblem.old).length = 0 ∧
    (originalCenterConflictsAt497 pairProblem (pointTable pairPayload []) 0).length = 0 ∧
    (originalCenterConflictsAt497 pairProblem (pointTable pairPayload [66,202]) 0).length = 0 ∧
    (originalCenterConflictsAt497 pairProblem (pointTable pairPayload [77]) 0).length = 1 ∧
    (originalCenterConflictsAt497 pairProblem (pointTable pairPayload [77]) 1).length = 0 := by
  decide +kernel

private def pairAttached497 (owners : List Nat) :
    Attached pairProblem.old.state.core.current.ordinary (pointTable pairPayload owners) :=
  ⟨by simp [pointTable],by
    intro q row
    have eq := List.mem_singleton.mp row
    subst q
    exact List.mem_cons_of_mem _ List.mem_cons_self⟩

private def pairView497 (n : Nat) : Ty :=
  if n = 0 then record 20 (pair (.base .int) (.base .str)) .emptyRecord
  else if n = 1 then pair (.base .int) (.base .str) else .emptyRecord

private def pairFitModel497 : I72.Model :=
  ⟨fun n => (pairView497 n,Common.rowEmpty),fun _ => none,
    fun slot => if slot = 0 then some (openTerm 20 1 2) else none⟩

theorem the_pair_receipt_refutes_an_actual_head_in_a_fitting_model497 :
    Fits pairProblem.old.state pairFitModel497 ∧
    exactPairReceipt497 ∈ originalCenterConflictsAt497 pairProblem (pointTable pairPayload [77]) 0 ∧
    ∀ capture : Nat → Capture, ¬ All₂ (DeepHead pairProblem.old.state.core capture)
      pairProblem.old.root.demand.arguments original.head := by
  have fit : Fits pairProblem.old.state pairFitModel497 := by
    refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
    · intro row mem; cases mem
    · intro pair mem; cases mem
    · intro row mem
      change row ∈ [openRow 0 20 1 2,⟨1,pairPayload⟩] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
    · intro row mem; cases mem
    · intro row mem
      change row ∈ pointOrigins at mem
      cases List.mem_singleton.mp mem
      rfl
  have receipt : exactPairReceipt497 ∈
      originalCenterConflictsAt497 pairProblem (pointTable pairPayload [77]) 0 :=
    (original_center_conflicts_at_its_real_cell_are_exact497 (pairAttached497 [77]) ..).mpr
      ⟨⟨rfl,⟨⟨0,[22],openTerm 20 1 2⟩,rfl,rfl,rfl⟩,List.mem_cons_self⟩,rfl,
        (checkOriginalRosterTailCandidate493_exact ..).mp (by decide +kernel),
        (backed_nonint_receipt_list_exact497 (pairAttached497 [77]) ..).mp (by
          decide +kernel)⟩
  obtain ⟨d,cell,no⟩ :=
    original_center_conflict_really_excludes_its_own_declaration497 (pairAttached497 [77]) receipt
  have same : d = original := Option.some.inj cell.1.symm
  exact ⟨fit,receipt,same ▸ no _ fit⟩

theorem wrong_arity_with_a_visible_raw_tag_has_no_typed_conflict_receipt497 :
    (originalCenterConflictsAt497 wrongArityProblem (pointTable wrongArityPayload [77]) 0).length = 0 ∧
    GeneralDeclarativeLowerKnown321.constructorTag wrongArityPayload = some (.primitive (.scalar .str) 1) := by
  exact ⟨by decide +kernel,rfl⟩

theorem the_old_scalar_mismatch_is_also_read_from_the_real_center_without_a_span497 :
    let p := strProblem
    let t := pointTable (.primitive (.scalar .str) []) [77]
    (originalWhereSpans497 p.old).length = 0 ∧
    (originalCenterConflictsAt497 p t 0).length = 1 ∧
    ((originalCenterConflictsAt497 p t 0).head?).map (fun x => (x.candidate.ordinal,x.backed.tag)) =
      some (0,.base .str) := by
  decide +kernel

#print axioms positive_typed_conflict_needs_the_real_owner_not_a_full_int_span497
#print axioms the_pair_receipt_refutes_an_actual_head_in_a_fitting_model497
#print axioms wrong_arity_with_a_visible_raw_tag_has_no_typed_conflict_receipt497
#print axioms the_old_scalar_mismatch_is_also_read_from_the_real_center_without_a_span497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
