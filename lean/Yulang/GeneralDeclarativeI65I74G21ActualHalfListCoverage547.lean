import Yulang.GeneralDeclarativeI65I74G21ActualHalfHeaderOrientation547

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open Yulang.G21OriginalKind535.SharedPlace546

def readWrittenCaptureHalves : List AuthoredNominal → Option (List WrittenCaptureHalf)
  | [] => some []
  | v::vs => do
    let a ← readWrittenCaptureHalf v
    let as ← readWrittenCaptureHalves vs
    pure (a::as)

theorem the_half_list_reader_preserves_every_original_visible_entry_in_order
    (vs : List AuthoredNominal) (as : List WrittenCaptureHalf)
    (got : readWrittenCaptureHalves vs = some as) : as.map WrittenCaptureHalf.view = vs := by
  induction vs generalizing as with
  | nil => cases Option.some.inj got; rfl
  | cons v vs ih =>
    unfold readWrittenCaptureHalves at got
    obtain ⟨a,one,rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨more,tail,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    simp only [List.map_cons,ih _ tail,every_read_half_renders_the_exact_original_view one]

theorem successful_organized_halves_can_all_be_read_by_the_original_captured_bundle_parser
    (halves : List WrittenCaptureHalf)
    (compatible : adjacentPairsGood (fun a b => (readCapturedCore [a.view,b.view]).isSome = true) halves) :
    (decodeAnyPlaceCaptured (halves.map WrittenCaptureHalf.view)).isSome = true := by
  match halves with
  | [] => rfl
  | [_] => cases compatible
  | a::b::rest =>
    have first := compatible.1
    have more := successful_organized_halves_can_all_be_read_by_the_original_captured_bundle_parser rest compatible.2
    cases h : readCapturedView [a.view,b.view] with
    | none => simp [readCapturedCore,h] at first
    | some pair =>
      cases h' : decodeAnyPlaceCaptured (rest.map WrittenCaptureHalf.view) with
      | none => simp [h'] at more
      | some tail =>
        change (decodeAnyPlaceCaptured (a.view :: b.view :: rest.map WrittenCaptureHalf.view)).isSome = true
        unfold decodeAnyPlaceCaptured
        rw [h]
        simp [h']

theorem every_successfully_reordered_half_list_is_an_actual_supported_source_bundle
    (as bs : List WrittenCaptureHalf)
    (paired : gatherPairs orientKnownHalves as.length as = some bs) :
    (readAnyPlaceCaptured (bs.map WrittenCaptureHalf.view)).isSome = true := by
  have eligible := successful_gathering_contains_only_the_selected_eligible_adjacent_pairs orientKnownHalves
    (fun a b => (readCapturedCore [a.view,b.view]).isSome = true)
    an_oriented_supported_half_pair_really_compiles_as_original_visible_syntax as.length as bs paired
  have got := successful_organized_halves_can_all_be_read_by_the_original_captured_bundle_parser bs eligible
  simp [readAnyPlaceCaptured,got]

end Yulang.G21OriginalKind535.FixedEffect545
