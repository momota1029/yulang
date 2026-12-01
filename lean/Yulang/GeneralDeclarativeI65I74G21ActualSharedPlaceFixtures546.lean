import Yulang.GeneralDeclarativeI65I74G21ActualSharedPlaceCheck546
import Yulang.GeneralDeclarativeI65I74G21ActualMultiCapturedEffectFixture545

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open GeneralDeclarativeI65 (State Model Fits)
open Yulang.G21OriginalKind535.Actual
open Yulang.G21OriginalKind535.Actual.Cyclic537

def actualSecondSharedCapture : CapturedArrow := {secondRealCapture with place := realCapture.place}

def actualSecondCompatibleCapture : CapturedArrow :=
  {actualSecondSharedCapture with valueName := realCapture.valueName}

def samePlaceSource (second : CapturedArrow) : State :=
  let s := fixedCaptureSource goodOriginalRows
  {s with current := {s.current with visible := realCapture.views ++ second.views}}

def actualFiniteInt (_ : Unit) : CommonNominalFullCarrier.Ty := .base .int

def actualSharedFirstCode : ArrowViewCode Unit Common.Occurrence :=
  ⟨31,9,(),(),⟨[firstMarker,secondMarker],[secondMarker]⟩⟩

def actualSharedSecondCode : ArrowViewCode Unit Common.Occurrence :=
  ⟨31,9,(),(),⟨[firstMarker],[thirdMarker]⟩⟩

def actualSharedFixtureCode (k : CapturedArrow) : Option (ArrowViewCode Unit Common.Occurrence) :=
  if k.valueName = 42 then some actualSharedFirstCode
  else if k.valueName = 43 then some actualSharedSecondCode else none

theorem the_overlapping_source_reader_really_reads_two_pairs_at_one_place :
    sharedBundleFrameData (samePlaceSource actualSecondSharedCapture) = some
      ([realCapture,actualSecondSharedCapture],goodOriginalRows,[actualRetainedSourceAtom543]) := rfl

theorem the_conflicting_fixture_codes_are_values_in_the_original_seed :
    ∀ k ∈ [realCapture,actualSecondSharedCapture], ∀ v, actualSharedFixtureCode k = some v →
      encodeActualFiniteArrow actualFiniteInt v.meaning =
        authoredCanonicalValue540 originalBundleSeed.assignment k.before := by
  intro k hk v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl
  · have e : actualSharedFirstCode = v := Option.some.inj hv
    subst v
    rfl
  · have e : actualSharedSecondCode = v := Option.some.inj hv
    subst v
    rfl

theorem two_original_shared_place_arrows_with_incompatible_effects_have_no_scoped_fit :
    checkOriginalSamePlaceAnswer (samePlaceSource actualSecondSharedCapture) actualSharedFixtureCode
        twoCapturedEffectTable negativeQuery = some .noModel ∧
    ¬ ∃ m, ScopedFit (samePlaceSource actualSecondSharedCapture) originalBundleSeed m := by
  exact certified_shared_place_conflict_makes_the_actual_original_frame_unsatisfiable
    the_overlapping_source_reader_really_reads_two_pairs_at_one_place actualFiniteInt
    (fun a b _ => Subsingleton.elim a b) actualSharedFixtureCode
    the_conflicting_fixture_codes_are_values_in_the_original_seed (by decide)
    twoCapturedEffectTable negativeQuery

def compatibleSharedTable : List (List Common.Occurrence) :=
  sampleTable ++ sampleTable

theorem actual_two_compatible_captures_constrain_distinct_free_rows_at_one_place :
    sharedBundleFrameData (samePlaceSource actualSecondCompatibleCapture) = some
      ([realCapture,actualSecondCompatibleCapture],goodOriginalRows,[actualRetainedSourceAtom543]) ∧
    knownCapturedEffects fixedCaptureSeed.assignment (supportRows compatibleSharedTable) 0
      [realCapture,actualSecondCompatibleCapture] :=
  ⟨rfl,rfl,rfl,trivial⟩

theorem two_original_compatible_pairs_can_share_a_place_in_an_actual_model :
    ∃ m, ScopedFit (samePlaceSource actualSecondCompatibleCapture) fixedCaptureSeed m := by
  have data := actual_two_compatible_captures_constrain_distinct_free_rows_at_one_place.1
  have cap := actual_two_compatible_captures_constrain_distinct_free_rows_at_one_place.2
  have same : samePlaceRepresentatives [realCapture,actualSecondCompatibleCapture] fixedCaptureSeed.assignment := by
    intro a ha b hb _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rfl
  have seed : Fits (retainedValueSeedFrame543 (samePlaceSource actualSecondCompatibleCapture)
      [actualRetainedSourceAtom543]) fixedCaptureSeed :=
    actual_old_native_seed_conditions_do_not_set_the_new_free_rows goodOriginalRows
  exact ((every_compatible_shared_bundle_answer_is_exact_for_the_original_fit data cap same seed
    positiveQuery).2.1.mp (by decide)).1

end Yulang.G21OriginalKind535.FixedEffect545
