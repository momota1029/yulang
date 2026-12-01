import Yulang.GeneralDeclarativeI65I74G21DisjointCapturedEffectBundle545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

structure CapturedBundleRead (vs : List AuthoredNominal) where
  captures : List CapturedArrow
  source : vs = combineVisible captures
  places : distinctCapturedPlaces captures
  independent : ∀ k ∈ captures, independentCapture k

def decodeCapturedBundle : (vs : List AuthoredNominal) → Option (CapturedBundleRead vs)
  | [] => some ⟨[],rfl,List.Pairwise.nil,fun _ h => False.elim (List.not_mem_nil h)⟩
  | [_] => none
  | a::b::tail => do
    let head ← readCapturedView [a,b]
    let rest ← decodeCapturedBundle tail
    if sep : rest.captures.all (fun other => decide (head.arrow.place ≠ other.place)) then
      pure ⟨head.arrow :: rest.captures,by
        change [a,b] ++ tail = head.arrow.views ++ combineVisible rest.captures
        exact (congrArg (fun xs => xs ++ tail) head.exactlyWritten).trans (congrArg (fun xs => head.arrow.views ++ xs) rest.source),
        .cons (fun k h => of_decide_eq_true (List.all_eq_true.mp sep k h)) rest.places,
        fun k h => by
          rcases List.mem_cons.mp h with rfl|seen
          · exact ⟨head.independentInput,head.independentOutput⟩
          · exact rest.independent k seen⟩
    else none

def readCapturedBundle (vs : List AuthoredNominal) : Option (List CapturedArrow) :=
  (decodeCapturedBundle vs).map (·.captures)

theorem each_read_bundle_uses_all_original_disjoint_visible_pairs_and_keeps_their_slot_evidence
    {vs : List AuthoredNominal} {ks : List CapturedArrow} (read : readCapturedBundle vs = some ks) :
    vs = combineVisible ks ∧ distinctCapturedPlaces ks ∧ ∀ k ∈ ks, independentCapture k := by
  obtain ⟨proof,_,rfl⟩ := Option.map_eq_some_iff.mp read
  exact ⟨proof.source,proof.places,proof.independent⟩

theorem compiled_bundle_is_exactly_the_original_visible_agreement_in_the_given_value_frame
    {vs : List AuthoredNominal} {ks : List CapturedArrow}
    (read : readCapturedBundle vs = some ks) {seed m : AuthoredAssignment541} {f : Rows}
    (cap : knownCapturedEffects seed f 0 ks) (same : remainValues seed m) :
    fits (combineFixed 0 ks) (fun n => (m n).2) f ↔ AuthoredViewAgreement540 m vs := by
  obtain ⟨source,places,stat⟩ := each_read_bundle_uses_all_original_disjoint_visible_pairs_and_keeps_their_slot_evidence read
  rw [source]
  exact disjoint_source_capture_groups_factor_exactly_into_their_independent_fixed_row_slots ks 0 places stat cap same

end Yulang.G21OriginalKind535.FixedEffect545
