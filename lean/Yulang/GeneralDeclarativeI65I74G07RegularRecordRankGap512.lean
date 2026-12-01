import Yulang.GeneralDeclarativeI65I74G07ClosedRankGapModelBoundary512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open CommonNominalSyntax (Layer)
open CommonNominalFullCarrier (Ty observeTy Equivalent record subtype_refl)
open GeneralNominalCommonBridge (Assignment)
open GeneralDeclarativeHead320 (Models)
open GeneralDeclarativeGraphRows321 (observed shapeOf)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open List410 (checkExactEscape)
open OpenTail414 (checkRawSiteCycle496 check_raw_site_cycle_exact496)

def regularRecordBody512 (label : Nat) : List (Layer Common.Row (Nat ⊕ CommonNominalSyntax.State Common.Row)) :=
  [.record label (.inl 0) .emptyRecord]

def regularRecordType512 (label : Nat) : Ty :=
  .record label (.block (regularRecordBody512 label) 0) .emptyRecord

theorem regular_record_one_step_unfolding_agrees_at_every_actual_observation_depth512
    (label depth : Nat) :
    observeTy depth (regularRecordType512 label) =
      observeTy depth (record label (regularRecordType512 label) .emptyRecord) := by
  cases depth <;> rfl

theorem regular_record_closes_its_genuine_typed_self_field_equation512 (label : Nat) :
    Equivalent (regularRecordType512 label) (record label (regularRecordType512 label) .emptyRecord) := by
  let t := regularRecordType512 label
  constructor
  · intro depth
    rw [← regular_record_one_step_unfolding_agrees_at_every_actual_observation_depth512 label depth]
    exact subtype_refl t depth
  · intro depth
    rw [← regular_record_one_step_unfolding_agrees_at_every_actual_observation_depth512 label depth]
    exact subtype_refl t depth

def actualRegularRecordGap512 : Raw511 :=
  ⟨⟨[],[(0,1),(2,3)]⟩,[⟨1,.variable 2⟩,⟨3,.variable 0⟩,
    ⟨0,.record 8 (.variable 1) (.primitive .emptyRecord [])⟩]⟩

def actualRegularRecordAssignment512 : Assignment :=
  fun _ => (regularRecordType512 8,Common.rowEmpty)

theorem the_genuine_record_rank_gap_has_an_ordinary_model_without_any_malformed_value512 :
    Models actualRegularRecordGap512 actualRegularRecordAssignment512 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a none
    cases none
  · intro a _
    exact subtype_refl _
  · intro e atEq
    change e ∈ [⟨1,.variable 2⟩,⟨3,.variable 0⟩,
      ⟨0,.record 8 (.variable 1) (.primitive .emptyRecord [])⟩] at atEq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atEq
    rcases atEq with rfl|rfl|rfl
    · exact ⟨subtype_refl _,subtype_refl _⟩
    · exact ⟨subtype_refl _,subtype_refl _⟩
    · exact regular_record_closes_its_genuine_typed_self_field_equation512 8

theorem genuine_typed_record_input_still_separates_the_original_raw_and_folded_rank_results512 :
    checkRawSiteCycle496 actualRegularRecordGap512 0 = false ∧
      checkRawSiteCycle496 (foldFlatRowsIntoBounds511 actualRegularRecordGap512) 0 = true := by decide +kernel

theorem fitted_genuine_record_without_original_raw_cycle_can_lack_an_old_rank_witness512 :
    Models actualRegularRecordGap512 actualRegularRecordAssignment512 ∧
      ¬AliasCycle actualRegularRecordGap512 (observed actualRegularRecordGap512) 0 ∧
      ¬∃ w, checkExactEscape actualRegularRecordGap512 0 w = true := by
  have flags := genuine_typed_record_input_still_separates_the_original_raw_and_folded_rank_results512
  refine ⟨the_genuine_record_rank_gap_has_an_ordinary_model_without_any_malformed_value512,
    (existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 ..).mp flags.1,?_⟩
  intro old
  exact ((an_old_C410_witness_exists_exactly_for_no_cycle_in_the_folded_rank_graph511 ..).mp old)
    ((check_raw_site_cycle_exact496 ..).mp flags.2)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
