import Yulang.GeneralDeclarativeI65I74G21CapturedBundleQuery545
import Yulang.GeneralDeclarativeI65I74G21ActualNonemptyCapturedEffect545

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 6400000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open Yulang.G21OriginalKind535.Actual
open Yulang.G21OriginalKind535.Actual.Cyclic537

def thirdMarker : Common.Occurrence := (111,[13])
def twoCapturedEffectTable : List (List Common.Occurrence) :=
  [[firstMarker,secondMarker],[secondMarker],[firstMarker],[thirdMarker]]

def secondRealCapture : CapturedArrow :=
  ⟨52,31,9,43,.base .int,.base .int,.var 19,.var 27⟩

def originalTwoCaptureSource : State :=
  let s := fixedCaptureSource goodOriginalRows
  {s with current := {s.current with visible := realCapture.views ++ secondRealCapture.views}}

def originalBundleSeed : Model :=
  {fixedCaptureSeed with assignment := fun n => (if n = 43 then
       CommonNominalFullCarrier.arrow (.base .int) (supportRows twoCapturedEffectTable 2)
           (.base .int) (supportRows twoCapturedEffectTable 3)
       else (fixedCaptureSeed.assignment n).1,(fixedCaptureSeed.assignment n).2)}

theorem both_anchored_arrows_read_from_two_actual_source_places_and_four_fixed_support_slots :
    bundleFrameData originalTwoCaptureSource = some
      ([realCapture,secondRealCapture],goodOriginalRows,[actualRetainedSourceAtom543]) ∧
    knownCapturedEffects originalBundleSeed.assignment (supportRows twoCapturedEffectTable) 0
      [realCapture,secondRealCapture] := ⟨rfl,rfl,rfl,trivial⟩

theorem a_repeated_group_place_is_outside_this_bundle_decoder_not_a_fabricated_refutation :
    (readCapturedBundle (realCapture.views ++ realCapture.views)).isNone = true := by decide

theorem the_real_two_capture_seed_still_fits_the_unchanged_native_obligations :
    Fits (retainedValueSeedFrame543 originalTwoCaptureSource [actualRetainedSourceAtom543]) originalBundleSeed := by
  have prior := actual_original_native_seed_checks_the_real_retained_value_atom543
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,prior.2⟩
  · intro atom h
    change atom ∈ [actualRetainedSourceAtom543] at h
    obtain rfl := List.mem_singleton.mp h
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

theorem cross_capture_queries_keep_both_positive_and_negative_original_meanings :
    answerCapturedBundle originalTwoCaptureSource twoCapturedEffectTable (.var 19,.var 5) = some .implied ∧
    answerCapturedBundle originalTwoCaptureSource twoCapturedEffectTable (.var 27,.var 7) = some .refuted := by decide

theorem a_real_two_capture_counterfit_preserves_all_original_values_and_both_fixed_effects :
    ∃ m, ScopedFit originalTwoCaptureSource originalBundleSeed m ∧
      m.nativeSyntax = originalBundleSeed.nativeSyntax ∧
      ¬ sourceQueryHolds (.var 27,.var 7) m := by
  have d := both_anchored_arrows_read_from_two_actual_source_places_and_four_fixed_support_slots.1
  have cap := both_anchored_arrows_read_from_two_actual_source_places_and_four_fixed_support_slots.2
  obtain ⟨m,made⟩ := a_refuted_bundle_query_has_an_executable_fit_candidate (seed := originalBundleSeed)
    d cross_capture_queries_keep_both_positive_and_negative_original_meanings.2
  exact ⟨m,bundle_counterfit_preserves_real_original_values_and_native_syntax d cap
    the_real_two_capture_seed_still_fits_the_unchanged_native_obligations made⟩

end Yulang.G21OriginalKind535.FixedEffect545
