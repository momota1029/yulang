import Yulang.GeneralDeclarativeI65I74G21FrameGroundCapture547
import Yulang.GeneralDeclarativeI65I74G21KnownPlaceOutcome546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546

abbrev CodedFrameGroundCapture := CapturedArrow × Option GroundArrowCode

def indexedFrameGroundCaptures (lookup : Nat → Option GroundPayloadCode) (table : List (List Common.Occurrence)) :
    Nat → List CapturedArrow → List CodedFrameGroundCapture
  | _,[] => []
  | off,k::ks => (k,frameGroundCapture lookup k table off) :: indexedFrameGroundCaptures lookup table (off+2) ks

theorem the_frame_ground_indexer_keeps_the_same_actual_written_captures
    (lookup : Nat → Option GroundPayloadCode) (t : List (List Common.Occurrence)) (off : Nat) (ks : List CapturedArrow) :
    (indexedFrameGroundCaptures lookup t off ks).map Prod.fst = ks := by
  induction ks generalizing off with
  | nil => rfl
  | cons k ks ih => simp [indexedFrameGroundCaptures,ih]

theorem every_indexed_frame_code_is_certified_in_the_actual_source_assignment
    (seed : AuthoredAssignment541) (lookup : Nat → Option GroundPayloadCode) (t : List (List Common.Occurrence))
    (off : Nat) (ks : List CapturedArrow)
    (cert : groundedValueFrame lookup seed) (caps : knownCapturedEffects seed (supportRows t) off ks) :
    ∀ at' ∈ indexedFrameGroundCaptures lookup t off ks, ∀ v, at'.2 = some v →
      encodeActualFiniteArrow GroundPayloadCode.meaning v.meaning =
        authoredCanonicalValue540 seed at'.1.before := by
  induction ks generalizing off with
  | nil => intro x h; cases h
  | cons k ks ih =>
    intro x hx v vOk
    change x ∈ ((k,frameGroundCapture lookup k t off) :: indexedFrameGroundCaptures lookup t (off+2) ks) at hx
    rcases List.mem_cons.mp hx with rfl|tail
    · exact a_ground_code_with_certified_parameters_matches_the_actual_captured_value lookup k seed cert t off caps.1 v vOk
    · exact ih (off+2) caps.2 x tail v vOk

theorem frame_indexed_agreement_is_the_actual_shared_place_agreement
    (seed : AuthoredAssignment541) (lookup : Nat → Option GroundPayloadCode) (t : List (List Common.Occurrence))
    (off : Nat) (ks : List CapturedArrow) :
    agreement (fun k : CodedFrameGroundCapture => k.1.place)
      (fun k => authoredCanonicalValue540 seed k.1.before) (indexedFrameGroundCaptures lookup t off ks)
      ↔ samePlaceRepresentatives ks seed := by
  have iso := the_frame_ground_indexer_keeps_the_same_actual_written_captures lookup t off ks
  constructor
  · intro h a ha b hb same
    rw [← iso] at ha hb
    obtain ⟨aa,hAa,ea⟩ := List.mem_map.mp ha
    obtain ⟨bb,hBb,eb⟩ := List.mem_map.mp hb
    subst a
    subst b
    exact h aa hAa bb hBb same
  · intro h a ha b hb same
    exact h a.1 (iso ▸ List.mem_map_of_mem ha) b.1 (iso ▸ List.mem_map_of_mem hb) same

def frameGroundSlotComparison (lookup : Nat → Option GroundPayloadCode) (t : List (List Common.Occurrence))
    (off : Nat) (ks : List CapturedArrow) : Check :=
  checkKnownPlaces (fun k : CodedFrameGroundCapture => k.1.place) Prod.snd (indexedFrameGroundCaptures lookup t off ks)

theorem a_certified_frame_table_checks_shared_place_agreement_without_changing_values
    (seed : AuthoredAssignment541) (lookup : Nat → Option GroundPayloadCode) (t : List (List Common.Occurrence)) (off : Nat)
    (ks : List CapturedArrow) (cert : groundedValueFrame lookup seed)
    (caps : knownCapturedEffects seed (supportRows t) off ks) :
    (frameGroundSlotComparison lookup t off ks = .yes → samePlaceRepresentatives ks seed) ∧
    (frameGroundSlotComparison lookup t off ks = .no → ¬ samePlaceRepresentatives ks seed) := by
  let entries := indexedFrameGroundCaptures lookup t off ks
  let place := fun k : CodedFrameGroundCapture => k.1.place
  have sound := every_indexed_frame_code_is_certified_in_the_actual_source_assignment seed lookup t off ks cert caps
  have exactCheck := the_known_place_outcomes_are_exact_and_keep_unknown_separate place Prod.snd entries
  let bridge := frame_indexed_agreement_is_the_actual_shared_place_agreement seed lookup t off ks
  constructor
  · intro ok
    obtain ⟨known,pairs⟩ := exactCheck.1.mp ok
    apply bridge.mp
    intro a ha b hb same
    obtain ⟨v,hv⟩ := known a ha
    obtain ⟨w,hw⟩ := known b hb
    exact (sound a ha v hv).symm.trans
      ((congrArg (encodeActualFiniteArrow GroundPayloadCode.meaning) (pairs a ha b hb same v w hv hw)).trans
        (sound b hb w hw))
  · intro bad agrees
    apply exactCheck.2.1.mp bad
    intro a ha b hb same v w hv hw
    apply the_actual_nominal_value_encoding_retains_all_arrow_fields GroundPayloadCode.meaning
      grounded_payload_codes_are_injective_in_the_original_type_syntax
    exact (sound a ha v hv).trans ((bridge.mpr agrees a ha b hb same).trans (sound b hb w hw).symm)

end Yulang.G21OriginalKind535.FixedEffect545
