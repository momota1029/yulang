import Yulang.GeneralDeclarativeI65I74G21GroundSharedPlaceAnswers546
import Yulang.GeneralDeclarativeI65I74G21ActualLiteralSharedPlaceAnswers546

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeI65 (State Model Fits)
open Yulang.G21OriginalKind535.Actual
open Yulang.G21OriginalKind535.Actual.Cyclic537

def writtenNestedDomainL : TyTerm Nat := .pair (.pair (.base .int) (.base .int)) (.base .int)
def writtenNestedDomainR : TyTerm Nat := .pair (.base .int) (.pair (.base .int) (.base .int))

def nestedCaptureLeft : CapturedArrow := {realCapture with domain := writtenNestedDomainL}
def nestedCaptureRight : CapturedArrow := {actualSecondSharedCapture with domain := writtenNestedDomainR}
def nestedCaptureCompatible : CapturedArrow := {actualSecondCompatibleCapture with domain := writtenNestedDomainL}

def nestedSharedState (second : CapturedArrow) : State :=
  let s := fixedCaptureSource goodOriginalRows
  {s with current := {s.current with visible := nestedCaptureLeft.views ++ second.views}}

def nestedSharedSeed : Model :=
  let old := fixedCaptureSeed
  let f := supportRows compatibleSharedTable
  {old with assignment := fun n =>
    (if n = 42 then CommonNominalFullCarrier.arrow
       (writtenNestedDomainL.eval CommonNominalFullCarrier.model old.assignment) (f 0) (.base .int) (f 1)
     else if n = 43 then CommonNominalFullCarrier.arrow
       (writtenNestedDomainR.eval CommonNominalFullCarrier.model old.assignment) (f 2) (.base .int) (f 3)
     else (old.assignment n).1,(old.assignment n).2)}

theorem the_two_original_nested_domains_have_exact_fixed_effect_evidence :
    knownCapturedEffects nestedSharedSeed.assignment (supportRows compatibleSharedTable) 0
      [nestedCaptureLeft,nestedCaptureRight] ∧
    knownCapturedEffects nestedSharedSeed.assignment (supportRows compatibleSharedTable) 0
      [nestedCaptureLeft,nestedCaptureCompatible] :=
  ⟨⟨rfl,rfl,trivial⟩,⟨rfl,rfl,trivial⟩⟩

theorem reversed_nesting_is_a_genuine_conflict_in_the_original_fixed_value_frame :
    answerGroundSharedPlaces (nestedSharedState nestedCaptureRight) compatibleSharedTable
      sharedFreeRowsQuery = some .noModel ∧
    ¬ ∃ m, ScopedFit (nestedSharedState nestedCaptureRight) nestedSharedSeed m := by
  have read : sharedBundleFrameData (nestedSharedState nestedCaptureRight) = some
      ([nestedCaptureLeft,nestedCaptureRight],goodOriginalRows,[actualRetainedSourceAtom543]) := rfl
  have bad := (exact_ground_slots_validate_original_representatives_without_a_value_oracle
    nestedSharedSeed.assignment compatibleSharedTable 0 [nestedCaptureLeft,nestedCaptureRight]
    the_two_original_nested_domains_have_exact_fixed_effect_evidence.1).2 (by decide)
  exact ⟨by decide,original_shared_place_value_conflict_has_no_scoped_fit read bad⟩

theorem equal_nested_values_are_not_rejected_and_keep_an_actual_fitting_refutation :
    answerGroundSharedPlaces (nestedSharedState nestedCaptureCompatible) compatibleSharedTable
      sharedFreeRowsQuery = some .refuted ∧
    ∃ m, ScopedFit (nestedSharedState nestedCaptureCompatible) nestedSharedSeed m ∧
      ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  have read : sharedBundleFrameData (nestedSharedState nestedCaptureCompatible) = some
      ([nestedCaptureLeft,nestedCaptureCompatible],goodOriginalRows,[actualRetainedSourceAtom543]) := rfl
  have seed : Fits (retainedValueSeedFrame543 (nestedSharedState nestedCaptureCompatible)
      [actualRetainedSourceAtom543]) nestedSharedSeed := by
    have prior := actual_old_native_seed_conditions_do_not_set_the_new_free_rows goodOriginalRows
    refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,prior.2⟩
    · intro a ha
      change a ∈ [actualRetainedSourceAtom543] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact CommonNominalFullCarrier.subtype_refl _
    · intro _ h
      cases h
    · intro eq h
      change eq ∈ [sameNumberRaw537,secondRawNominal537,rawLeaf] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
      · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
      · exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
    · intro _ h
      cases h
  have exactAnswers := resolved_ground_slot_codes_give_exact_original_answers_including_nested_pairs read
    compatibleSharedTable sharedFreeRowsQuery the_two_original_nested_domains_have_exact_fixed_effect_evidence.2
    seed (by decide)
  exact ⟨by decide,exactAnswers.2.2.mp (by decide)⟩

end Yulang.G21OriginalKind535.FixedEffect545
