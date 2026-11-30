import Yulang.GeneralDeclarativeI65I74G21FrameGroundSharedAnswers547
import Yulang.GeneralDeclarativeI65I74G21ActualBalancedCounterfit547

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (Model Fits)
open Yulang.G21OriginalKind535.SharedPlace546
open Yulang.G21OriginalKind535.Actual
open Yulang.G21OriginalKind535.Actual.Cyclic537

def actualFrameGroundLookup (n : Nat) : Option GroundPayloadCode :=
  if n = 1000 then some (.base .int) else none

def actualFrameGroundSeed : Model :=
  {fixedCaptureSeed with assignment := fun n =>
    (if n = 1000 then .base .int else (fixedCaptureSeed.assignment n).1,(fixedCaptureSeed.assignment n).2)}

theorem the_fixture_value_code_is_justified_by_the_actual_unchanged_value_lookup :
    groundedValueFrame actualFrameGroundLookup actualFrameGroundSeed.assignment := by
  intro n c got
  by_cases h : n = 1000
  · subst n
    have hc : GroundPayloadCode.base .int = c := Option.some.inj got
    subst c
    rfl
  · simp [actualFrameGroundLookup,h] at got

theorem a_written_input_type_variable_can_use_one_certified_old_value_without_assigning_a_new_value :
    answerFrameGroundSharedPlaces (samePlaceSource actualNonliteralCapture) actualFrameGroundLookup
      compatibleSharedTable sharedFreeRowsQuery = some .refuted ∧
    ∃ m, ScopedFit (samePlaceSource actualNonliteralCapture) actualFrameGroundSeed m ∧
      ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  have read := unsupported_value_type_in_an_original_capture_is_unknown_not_a_false_rejection.1
  have cap : knownCapturedEffects actualFrameGroundSeed.assignment (supportRows compatibleSharedTable) 0
      [realCapture,actualNonliteralCapture] := ⟨rfl,rfl,trivial⟩
  have seed : Fits (retainedValueSeedFrame543 (samePlaceSource actualNonliteralCapture)
      [actualRetainedSourceAtom543]) actualFrameGroundSeed := by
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
  have exactAnswers := an_exact_seed_variable_lookup_extends_the_actual_fixed_row_answer read
    actualFrameGroundLookup the_fixture_value_code_is_justified_by_the_actual_unchanged_value_lookup
    compatibleSharedTable sharedFreeRowsQuery cap seed (by decide)
  exact ⟨by decide,exactAnswers.2.2.mp (by decide)⟩

theorem the_same_actual_variable_without_a_code_returns_no_decision :
    answerFrameGroundSharedPlaces (samePlaceSource actualNonliteralCapture) (fun _ => none)
      compatibleSharedTable sharedFreeRowsQuery = none := rfl

end Yulang.G21OriginalKind535.FixedEffect545
