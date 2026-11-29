import Yulang.GeneralDeclarativeI65I74FittedOriginUniqueness497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 12000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open CommonNominalFullCarrier (Ty record subtype_refl)
open Checker408 (Problem)
open RetainedFull445 (liftProblem FullProblem)

def repeatedPointOrigins497 : List Origin :=
  pointOrigins ++ [⟨0,[1234,55],openTerm 20 1 2⟩]
def repeatedPointProblem497 : FullProblem :=
  liftProblem ((sourceBuild [original] (pointRaw) repeatedPointOrigins497 [61] ⟨0,0,0⟩).get rfl)
def repeatedPointTable497 : Table := ⟨[intRow 1],[],[]⟩

private def pointIntView497 (n : Nat) : Ty :=
  if n = 0 then record 20 (.base .int) .emptyRecord
  else if n = 1 then .base .int else .emptyRecord

private def fittingRepeatedModel497 : I72.Model :=
  ⟨fun n => (pointIntView497 n,Common.rowEmpty),fun _ => none,
    fun slot => if slot = 0 then some (openTerm 20 1 2) else none⟩

theorem same_physical_origin_payload_with_different_issuers_is_fitting497 :
    Fits repeatedPointProblem497.old.state fittingRepeatedModel497 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row mem; cases mem
  · intro pair mem; cases mem
  · intro row mem
    change row ∈ [openRow 0 20 1 2,intRow 1] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem; cases mem
  · intro row mem
    change row ∈ repeatedPointOrigins497 at mem
    simp only [repeatedPointOrigins497,pointOrigins,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rfl

def originIndices497 (c : Capture) : Nat × Nat × Nat := (c.lower,c.center,c.upper)
def pointDigest497 : OriginalWhereDigest496 := ⟨0,66,[61,0],2,2,2⟩

theorem all_eight_physical_spans_point_to_one_actual_where_input497 :
    let receipts := originalAvailabilityAt497 repeatedPointProblem497 repeatedPointTable497 0
    receipts.map (fun r => originIndices497 r.span.origins) =
      [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)] ∧
    receipts.map OriginalAvailabilityReceipt497.digest = List.replicate 8 pointDigest497 ∧
    receipts.map OriginalAvailabilityReceipt497.availability = List.replicate 8 .delayed :=
  by decide +kernel

def incompatiblePointOrigins497 : List Origin :=
  pointOrigins ++ [⟨0,[1234,55],openTerm 20 1 3⟩]
def incompatiblePointRows497 : GeneralDeclarativeHead320.State :=
  {pointRaw with equations := (pointRaw).equations ++ [openRow 0 20 1 3]}
def incompatiblePoint497 : FullProblem :=
  liftProblem ((sourceBuild [original] incompatiblePointRows497 incompatiblePointOrigins497
      [61] ⟨0,0,0⟩).get rfl)

theorem no_model_fits_two_distinct_native_payloads_at_the_one_slot497 (m : I72.Model) :
    ¬ Fits incompatiblePoint497.old.state m := by
  intro fit
  have first : OriginalOriginPoint497 incompatiblePoint497.old.state.core.origins 0 ⟨0,20,1,2⟩ :=
    ⟨⟨0,[22],openTerm 20 1 2⟩,rfl,rfl,rfl⟩
  have second : OriginalOriginPoint497 incompatiblePoint497.old.state.core.origins 0 ⟨1,20,1,3⟩ :=
    ⟨⟨0,[1234,55],openTerm 20 1 3⟩,rfl,rfl,rfl⟩
  have impossible := (a_fitting_native_slot_has_one_open_origin_payload497 m fit first second).2.2
  contradiction

theorem raw_inventory_keeps_both_physically_written_spans_and_does_not_choose_one497 :
    let receipts := originalAvailabilityAt497 incompatiblePoint497 repeatedPointTable497 0
    receipts.map OriginalAvailabilityReceipt497.digest =
      [pointDigest497,{pointDigest497 with lower := 3,center := 3,upper := 3}] ∧
    receipts.map OriginalAvailabilityReceipt497.availability = [.delayed,.delayed] :=
  by decide +kernel

#print axioms a_fitting_native_slot_has_one_open_origin_payload497
#print axioms fitted_spans_agree_on_the_semantic_input_but_not_necessarily_the_source_indices497
#print axioms a_fitting_original_cell_cannot_report_two_different_source_where_digests497
#print axioms same_physical_origin_payload_with_different_issuers_is_fitting497
#print axioms all_eight_physical_spans_point_to_one_actual_where_input497
#print axioms no_model_fits_two_distinct_native_payloads_at_the_one_slot497
#print axioms raw_inventory_keeps_both_physically_written_spans_and_does_not_choose_one497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
