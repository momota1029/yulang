import Yulang.GeneralDeclarativeI65I74G21DisjointCapturedEffectBundle545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

def samePlaceRepresentatives (ks : List CapturedArrow) (m : AuthoredAssignment541) : Prop :=
  ∀ k ∈ ks, ∀ l ∈ ks, k.place = l.place →
    authoredCanonicalValue540 m k.before = authoredCanonicalValue540 m l.before

theorem representative_is_fixed_by_the_actual_value_frame (k : CapturedArrow)
    {seed m : AuthoredAssignment541} (h : remainValues seed m) :
    authoredCanonicalValue540 seed k.before = authoredCanonicalValue540 m k.before := by
  simp only [authoredCanonicalValue540,CapturedArrow.before,List.map_cons,List.map_nil,
    GeneralDeclarativeWitnessDeclaredState357.evaluate,Core.PresenceGeneration.TyTerm.eval]
  rw [h k.valueName]

theorem same_place_representatives_are_invariant_under_actual_row_overwrite
    (ks : List CapturedArrow) {seed m : AuthoredAssignment541} (h : remainValues seed m) :
    samePlaceRepresentatives ks seed ↔ samePlaceRepresentatives ks m := by
  constructor <;> intro all k hk l hl place
  · rw [← representative_is_fixed_by_the_actual_value_frame k h,
      ← representative_is_fixed_by_the_actual_value_frame l h]
    exact all k hk l hl place
  · rw [representative_is_fixed_by_the_actual_value_frame k h,
      representative_is_fixed_by_the_actual_value_frame l h]
    exact all k hk l hl place

theorem a_bundled_view_has_an_actual_capture_with_the_same_place
    {ks : List CapturedArrow} {v : AuthoredNominal} (h : v ∈ combineVisible ks) :
    ∃ k ∈ ks, v ∈ k.views ∧ v.place = k.place := by
  obtain ⟨k,hk,hv⟩ := List.mem_flatMap.mp h
  exact ⟨k,hk,hv,each_capture_entry_keeps_its_actual_place k v hv⟩

theorem same_place_visible_agreement_is_exactly_local_and_representative_agreement
    (ks : List CapturedArrow) (m : AuthoredAssignment541) :
    AuthoredViewAgreement540 m (combineVisible ks) ↔
      (∀ k ∈ ks, AuthoredViewAgreement540 m k.views) ∧ samePlaceRepresentatives ks m := by
  constructor
  · intro all
    refine ⟨?_,?_⟩
    · intro k hk v hv w hw place
      exact all v (List.mem_flatMap.mpr ⟨k,hk,hv⟩) w (List.mem_flatMap.mpr ⟨k,hk,hw⟩) place
    · intro k hk l hl place
      exact all k.before (List.mem_flatMap.mpr ⟨k,hk,List.Mem.head _⟩)
        l.before (List.mem_flatMap.mpr ⟨l,hl,List.Mem.head _⟩) place
  · intro ⟨loc,rep⟩ v hv w hw equal
    obtain ⟨k,hk,vk,kp⟩ := a_bundled_view_has_an_actual_capture_with_the_same_place hv
    obtain ⟨l,hl,wl,lp⟩ := a_bundled_view_has_an_actual_capture_with_the_same_place hw
    have vk' := loc k hk v vk k.before (List.Mem.head _) kp
    have wl' := loc l hl w wl l.before (List.Mem.head _) lp
    exact vk'.trans ((rep k hk l hl (kp.symm.trans (equal.trans lp))).trans wl'.symm)

theorem combined_fixed_rows_exactly_enforce_each_written_local_pair
    (ks : List CapturedArrow) (off : Nat) {seed m : AuthoredAssignment541} {f : Rows}
    (free : ∀ k ∈ ks, independentCapture k)
    (cap : knownCapturedEffects seed f off ks) (same : remainValues seed m) :
    fits (combineFixed off ks) (fun n => (m n).2) f ↔
      ∀ k ∈ ks, AuthoredViewAgreement540 m k.views := by
  induction ks generalizing off with
  | nil => simp [fits,combineFixed]
  | cons k ks ih =>
    have data := free k (List.Mem.head _)
    change fits (shiftFixedConstraints off k.constraints ++ combineFixed (off+2) ks)
      (fun n => (m n).2) f ↔ _
    rw [fixed_constraints_append,shifted_fixed_constraints_preserve_the_identical_row_inclusions_in_their_slot,
        read_captured_arrow_constraints_are_exact_in_the_preserved_value_frame
          k data.1 data.2 cap.1 same,
        ih (off+2) (fun l hl => free l (List.Mem.tail _ hl)) cap.2]
    constructor
    · intro both l inside
      rcases List.mem_cons.mp inside with rfl|inTail
      · exact both.1
      · exact both.2 l inTail
    · intro all
      exact ⟨all k (List.Mem.head _),fun l inside => all l (List.Mem.tail _ inside)⟩

theorem conflicting_fixed_representatives_cannot_be_repaired_by_any_row_replacement
    (ks : List CapturedArrow) {seed m : AuthoredAssignment541} (same : remainValues seed m)
    (conflict : ¬ samePlaceRepresentatives ks seed) :
    ¬ AuthoredViewAgreement540 m (combineVisible ks) := by
  intro agreed
  exact conflict ((same_place_representatives_are_invariant_under_actual_row_overwrite ks same).mpr
    ((same_place_visible_agreement_is_exactly_local_and_representative_agreement ks m).mp agreed).2)

theorem arbitrary_source_places_factor_into_fixed_row_checks_and_a_value_frame_check
    (ks : List CapturedArrow) (off : Nat) {seed m : AuthoredAssignment541} {f : Rows}
    (free : ∀ k ∈ ks, independentCapture k) (cap : knownCapturedEffects seed f off ks)
    (same : remainValues seed m) :
    AuthoredViewAgreement540 m (combineVisible ks) ↔
      fits (combineFixed off ks) (fun n => (m n).2) f ∧ samePlaceRepresentatives ks seed := by
  exact (same_place_visible_agreement_is_exactly_local_and_representative_agreement ks m).trans
    (and_congr (combined_fixed_rows_exactly_enforce_each_written_local_pair ks off free cap same).symm
      (same_place_representatives_are_invariant_under_actual_row_overwrite ks same).symm)

end Yulang.G21OriginalKind535.FixedEffect545
