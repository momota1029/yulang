import Yulang.GeneralDeclarativeI65I74G21LiteralSharedPlaceAnswers546
import Yulang.GeneralDeclarativeI65I74G21ActualSharedPlaceCounterfit546

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open GeneralDeclarativeI65 (Fits)
open Yulang.G21OriginalKind535.Actual.Cyclic537

theorem the_original_shared_arrows_use_the_two_actual_table_intervals :
    knownCapturedEffects originalBundleSeed.assignment (supportRows twoCapturedEffectTable) 0
      [realCapture,actualSecondSharedCapture] := by
  exact both_anchored_arrows_read_from_two_actual_source_places_and_four_fixed_support_slots.2

theorem attached_literal_slots_conflict_in_the_actual_original_overlapping_fixture :
    answerLiteralSharedPlaces (samePlaceSource actualSecondSharedCapture) twoCapturedEffectTable
      positiveQuery = some .noModel ∧
    ¬ ∃ m, ScopedFit (samePlaceSource actualSecondSharedCapture) originalBundleSeed m := by
  have read := the_overlapping_source_reader_really_reads_two_pairs_at_one_place
  have classify : literalSlotComparison twoCapturedEffectTable 0 [realCapture,actualSecondSharedCapture] = .no := by decide
  have seed : Fits (retainedValueSeedFrame543 (samePlaceSource actualSecondSharedCapture)
      [actualRetainedSourceAtom543]) originalBundleSeed :=
    the_real_two_capture_seed_still_fits_the_unchanged_native_obligations
  have exactAnswers := resolved_literal_slot_codes_give_exact_answers_without_a_caller_supplied_comparer
    read twoCapturedEffectTable positiveQuery the_original_shared_arrows_use_the_two_actual_table_intervals
    seed (by rw [classify]; decide)
  exact ⟨by decide,exactAnswers.1.mp (by decide)⟩

theorem the_literal_adapter_reconstructs_a_real_shared_place_query_refutation :
    answerLiteralSharedPlaces (samePlaceSource actualSecondCompatibleCapture) compatibleSharedTable
      sharedFreeRowsQuery = some .refuted ∧
    ∃ m, ScopedFit (samePlaceSource actualSecondCompatibleCapture) fixedCaptureSeed m ∧
      ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  obtain ⟨read,cap⟩ := actual_two_compatible_captures_constrain_distinct_free_rows_at_one_place
  have seed : Fits (retainedValueSeedFrame543 (samePlaceSource actualSecondCompatibleCapture)
      [actualRetainedSourceAtom543]) fixedCaptureSeed :=
    actual_old_native_seed_conditions_do_not_set_the_new_free_rows goodOriginalRows
  have resolved : literalSlotComparison compatibleSharedTable 0 [realCapture,actualSecondCompatibleCapture]
      ≠ .unknown := by decide
  have exactAnswers := resolved_literal_slot_codes_give_exact_answers_without_a_caller_supplied_comparer
    read compatibleSharedTable sharedFreeRowsQuery cap seed resolved
  exact ⟨by decide,exactAnswers.2.2.mp (by decide)⟩

def actualNonliteralCapture : CapturedArrow := {actualSecondCompatibleCapture with domain := .var 1000}

theorem unsupported_value_type_in_an_original_capture_is_unknown_not_a_false_rejection :
    sharedBundleFrameData (samePlaceSource actualNonliteralCapture) = some
      ([realCapture,actualNonliteralCapture],goodOriginalRows,[actualRetainedSourceAtom543]) ∧
    answerLiteralSharedPlaces (samePlaceSource actualNonliteralCapture) compatibleSharedTable
      sharedFreeRowsQuery = none := by
  exact ⟨rfl,rfl⟩

end Yulang.G21OriginalKind535.FixedEffect545
