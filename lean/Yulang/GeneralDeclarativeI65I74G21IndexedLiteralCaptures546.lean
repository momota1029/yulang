import Yulang.GeneralDeclarativeI65I74G21LiteralCaptureCodes546
import Yulang.GeneralDeclarativeI65I74G21KnownPlaceOutcome546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open Inference (Base)

abbrev CodedLiteralCapture := CapturedArrow × Option LiteralArrowCode

def indexedLiteralCaptures (table : List (List Common.Occurrence)) :
    Nat → List CapturedArrow → List CodedLiteralCapture
  | _,[] => []
  | off,k::ks => (k,codeWrittenCaptureAt k table off) :: indexedLiteralCaptures table (off+2) ks

theorem indexing_fixed_effects_keeps_the_same_written_capture_list
    (t : List (List Common.Occurrence)) (off : Nat) (ks : List CapturedArrow) :
    (indexedLiteralCaptures t off ks).map Prod.fst = ks := by
  induction ks generalizing off with
  | nil => rfl
  | cons k ks ih => simp [indexedLiteralCaptures,ih]

theorem every_code_in_the_slot_table_is_certified_by_the_original_seed
    (seed : AuthoredAssignment541) (t : List (List Common.Occurrence))
    (off : Nat) (ks : List CapturedArrow)
    (caps : knownCapturedEffects seed (supportRows t) off ks) :
    ∀ at' ∈ indexedLiteralCaptures t off ks, ∀ v, at'.2 = some v →
      encodeActualFiniteArrow literalBaseMeaning v.meaning =
        authoredCanonicalValue540 seed at'.1.before := by
  induction ks generalizing off with
  | nil => intro x h; cases h
  | cons k ks ih =>
    intro x hx v vOk
    change x ∈ ((k,codeWrittenCaptureAt k t off) :: indexedLiteralCaptures t (off+2) ks) at hx
    rcases List.mem_cons.mp hx with rfl|tail
    · exact written_capture_slot_codes_are_certified_by_the_fixed_effect_evidence k seed t off caps.1 v vOk
    · exact ih (off+2) caps.2 x tail v vOk

theorem same_place_agreement_for_indexed_captures_is_the_original_representative_check
    (seed : AuthoredAssignment541) (t : List (List Common.Occurrence))
    (off : Nat) (ks : List CapturedArrow) :
    agreement (fun k : CodedLiteralCapture => k.1.place)
      (fun k => authoredCanonicalValue540 seed k.1.before) (indexedLiteralCaptures t off ks)
      ↔ samePlaceRepresentatives ks seed := by
  have iso := indexing_fixed_effects_keeps_the_same_written_capture_list t off ks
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

def literalSlotComparison (t : List (List Common.Occurrence))
    (off : Nat) (ks : List CapturedArrow) : Check :=
  checkKnownPlaces (fun k : CodedLiteralCapture => k.1.place) Prod.snd (indexedLiteralCaptures t off ks)

theorem exact_supported_slots_can_certify_original_representatives_or_exhibit_a_conflict
    (seed : AuthoredAssignment541) (t : List (List Common.Occurrence)) (off : Nat)
    (ks : List CapturedArrow) (caps : knownCapturedEffects seed (supportRows t) off ks) :
    (literalSlotComparison t off ks = .yes → samePlaceRepresentatives ks seed) ∧
    (literalSlotComparison t off ks = .no → ¬ samePlaceRepresentatives ks seed) := by
  let entries := indexedLiteralCaptures t off ks
  let place := fun k : CodedLiteralCapture => k.1.place
  have sound := every_code_in_the_slot_table_is_certified_by_the_original_seed seed t off ks caps
  have exactCheck := the_known_place_outcomes_are_exact_and_keep_unknown_separate place Prod.snd entries
  let bridge := same_place_agreement_for_indexed_captures_is_the_original_representative_check seed t off ks
  constructor
  · intro ok
    obtain ⟨known,pairs⟩ := exactCheck.1.mp ok
    apply bridge.mp
    intro a ha b hb same
    obtain ⟨v,hv⟩ := known a ha
    obtain ⟨w,hw⟩ := known b hb
    exact (sound a ha v hv).symm.trans
      ((congrArg (encodeActualFiniteArrow literalBaseMeaning) (pairs a ha b hb same v w hv hw)).trans
        (sound b hb w hw))
  · intro bad agrees
    apply exactCheck.2.1.mp bad
    intro a ha b hb same v w hv hw
    apply the_actual_nominal_value_encoding_retains_all_arrow_fields literalBaseMeaning
      literal_base_codes_have_distinct_actual_type_representations
    exact (sound a ha v hv).trans ((bridge.mpr agrees a ha b hb same).trans (sound b hb w hw).symm)

end Yulang.G21OriginalKind535.FixedEffect545
