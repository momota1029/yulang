import Yulang.GeneralDeclarativeI65I74G21GroundCaptureCodes546
import Yulang.GeneralDeclarativeI65I74G21KnownPlaceOutcome546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546

abbrev CodedGroundCapture := CapturedArrow × Option GroundArrowCode

def indexedGroundCaptures (table : List (List Common.Occurrence)) :
    Nat → List CapturedArrow → List CodedGroundCapture
  | _,[] => []
  | off,k::ks => (k,groundCaptureCode k table off) :: indexedGroundCaptures table (off+2) ks

theorem indexing_ground_slots_does_not_change_the_written_capture_list
    (t : List (List Common.Occurrence)) (off : Nat) (ks : List CapturedArrow) :
    (indexedGroundCaptures t off ks).map Prod.fst = ks := by
  induction ks generalizing off with
  | nil => rfl
  | cons k ks ih => simp [indexedGroundCaptures,ih]

theorem all_indexed_ground_codes_read_the_actual_old_values
    (seed : AuthoredAssignment541) (t : List (List Common.Occurrence))
    (off : Nat) (ks : List CapturedArrow)
    (caps : knownCapturedEffects seed (supportRows t) off ks) :
    ∀ at' ∈ indexedGroundCaptures t off ks, ∀ v, at'.2 = some v →
      encodeActualFiniteArrow GroundPayloadCode.meaning v.meaning =
        authoredCanonicalValue540 seed at'.1.before := by
  induction ks generalizing off with
  | nil => intro x h; cases h
  | cons k ks ih =>
    intro x hx v vOk
    change x ∈ ((k,groundCaptureCode k t off) :: indexedGroundCaptures t (off+2) ks) at hx
    rcases List.mem_cons.mp hx with rfl|tail
    · exact a_ground_capture_code_preserves_actual_nested_type_and_finite_effect_fields k seed t off caps.1 v vOk
    · exact ih (off+2) caps.2 x tail v vOk

theorem same_place_agreement_for_indexed_ground_slots_is_the_original_representative_check
    (seed : AuthoredAssignment541) (t : List (List Common.Occurrence))
    (off : Nat) (ks : List CapturedArrow) :
    agreement (fun k : CodedGroundCapture => k.1.place)
      (fun k => authoredCanonicalValue540 seed k.1.before) (indexedGroundCaptures t off ks)
      ↔ samePlaceRepresentatives ks seed := by
  have iso := indexing_ground_slots_does_not_change_the_written_capture_list t off ks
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

def groundSlotComparison (t : List (List Common.Occurrence))
    (off : Nat) (ks : List CapturedArrow) : Check :=
  checkKnownPlaces (fun k : CodedGroundCapture => k.1.place) Prod.snd (indexedGroundCaptures t off ks)

theorem exact_ground_slots_validate_original_representatives_without_a_value_oracle
    (seed : AuthoredAssignment541) (t : List (List Common.Occurrence)) (off : Nat)
    (ks : List CapturedArrow) (caps : knownCapturedEffects seed (supportRows t) off ks) :
    (groundSlotComparison t off ks = .yes → samePlaceRepresentatives ks seed) ∧
    (groundSlotComparison t off ks = .no → ¬ samePlaceRepresentatives ks seed) := by
  let entries := indexedGroundCaptures t off ks
  let place := fun k : CodedGroundCapture => k.1.place
  have sound := all_indexed_ground_codes_read_the_actual_old_values seed t off ks caps
  have exactCheck := the_known_place_outcomes_are_exact_and_keep_unknown_separate place Prod.snd entries
  let bridge := same_place_agreement_for_indexed_ground_slots_is_the_original_representative_check seed t off ks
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
