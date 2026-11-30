import Yulang.GeneralDeclarativeI65I74G21SharedCapturedPlace546

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

structure AnyPlaceCapturedRead (vs : List AuthoredNominal) where
  captures : List CapturedArrow
  written : vs = combineVisible captures
  independent : ∀ k ∈ captures, independentCapture k

def decodeAnyPlaceCaptured (vs : List AuthoredNominal) : Option (AnyPlaceCapturedRead vs) :=
  match vs with
  | [] => some ⟨[],rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  | [_] => none
  | a::b::rest => do
    let v ← readCapturedView [a,b]
    let tail ← decodeAnyPlaceCaptured rest
    pure ⟨v.arrow::tail.captures,by
      change [a,b] ++ rest = v.arrow.views ++ combineVisible tail.captures
      exact (congrArg (fun l => l ++ rest) v.exactlyWritten).trans
        (congrArg (fun l => v.arrow.views ++ l) tail.written),
      fun k hk => by
        rcases List.mem_cons.mp hk with rfl|seen
        · exact ⟨v.independentInput,v.independentOutput⟩
        · exact tail.independent _ seen⟩

def readAnyPlaceCaptured (vs : List AuthoredNominal) : Option (List CapturedArrow) :=
  (decodeAnyPlaceCaptured vs).map (·.captures)

theorem the_shared_place_reader_keeps_every_written_pair_and_independent_type
    {vs : List AuthoredNominal} {ks : List CapturedArrow} (get : readAnyPlaceCaptured vs = some ks) :
    vs = combineVisible ks ∧ ∀ k ∈ ks, independentCapture k := by
  obtain ⟨proof,_,rfl⟩ := Option.map_eq_some_iff.mp get
  exact ⟨proof.written,proof.independent⟩

theorem the_shared_place_reader_is_exact_with_the_actual_value_frame_check
    {vs : List AuthoredNominal} {ks : List CapturedArrow} (get : readAnyPlaceCaptured vs = some ks)
    {seed m : AuthoredAssignment541} {f : Rows} (cap : knownCapturedEffects seed f 0 ks)
    (same : remainValues seed m) :
    AuthoredViewAgreement540 m vs ↔
      fits (combineFixed 0 ks) (fun n => (m n).2) f ∧ samePlaceRepresentatives ks seed := by
  obtain ⟨written,freedom⟩ := the_shared_place_reader_keeps_every_written_pair_and_independent_type get
  rw [written]
  exact arbitrary_source_places_factor_into_fixed_row_checks_and_a_value_frame_check ks 0 freedom cap same

theorem a_read_same_place_conflict_rejects_all_row_overwrites_not_only_one
    {vs : List AuthoredNominal} {ks : List CapturedArrow} (get : readAnyPlaceCaptured vs = some ks)
    {seed m : AuthoredAssignment541} (same : remainValues seed m) (conflict : ¬ samePlaceRepresentatives ks seed) :
    ¬ AuthoredViewAgreement540 m vs := by
  rw [(the_shared_place_reader_keeps_every_written_pair_and_independent_type get).1]
  exact conflicting_fixed_representatives_cannot_be_repaired_by_any_row_replacement ks same conflict

end Yulang.G21OriginalKind535.FixedEffect545
