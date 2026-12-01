import Yulang.GeneralDeclarativeI65I74G21KnownPlaceOutcome546
import Yulang.GeneralDeclarativeI65I74G21ActualFiniteArrowEncoding546
import Yulang.GeneralDeclarativeI65I74G21SharedCapturedBundleQuery546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (RowTerm)
open CommonNominalFullCarrier (Ty)

def originalRepresentativeStatus {Atom : Type} [DecidableEq Atom]
    (view : CapturedArrow → Option (ArrowViewCode Atom Common.Occurrence))
    (ks : List CapturedArrow) : RepresentativeStatus :=
  match checkKnownPlaces CapturedArrow.place view ks with
  | .yes => .compatible
  | .no => .conflict
  | .unknown => .unknown

theorem original_representative_status_is_checked_against_the_old_authored_values
    {Atom : Type} [DecidableEq Atom] (atom : Atom → Ty)
    (inj : ∀ x y, atom x = atom y → x = y)
    (view : CapturedArrow → Option (ArrowViewCode Atom Common.Occurrence))
    (ks : List CapturedArrow) (seed : Model)
    (checked : ∀ k ∈ ks, ∀ v, view k = some v →
      encodeActualFiniteArrow atom v.meaning = authoredCanonicalValue540 seed.assignment k.before) :
    representativeStatusIsValid ks seed (originalRepresentativeStatus view ks) := by
  let answers := the_known_place_outcomes_are_exact_and_keep_unknown_separate CapturedArrow.place view ks
  unfold originalRepresentativeStatus
  cases h : checkKnownPlaces CapturedArrow.place view ks
  · change samePlaceRepresentatives ks seed.assignment
    obtain ⟨allDecoded,allAgree⟩ := answers.1.mp h
    intro k hk l hl places
    obtain ⟨v,hv⟩ := allDecoded k hk
    obtain ⟨w,hw⟩ := allDecoded l hl
    exact (checked k hk v hv).symm.trans
      ((congrArg (encodeActualFiniteArrow atom) (allAgree k hk l hl places v w hv hw)).trans (checked l hl w hw))
  · change ¬ samePlaceRepresentatives ks seed.assignment
    intro agrees
    apply answers.2.1.mp h
    intro k hk l hl places v w hv hw
    apply the_actual_nominal_value_encoding_retains_all_arrow_fields atom inj
    exact (checked k hk v hv).trans ((agrees k hk l hl places).trans (checked l hl w hw).symm)
  · exact True.intro

def checkOriginalSamePlaceAnswer {Atom : Type} [DecidableEq Atom] (s : State)
    (view : CapturedArrow → Option (ArrowViewCode Atom Common.Occurrence))
    (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Answer := do
  let (ks,_,_) ← sharedBundleFrameData s
  checkedRepresentativeAnswer s table (originalRepresentativeStatus view ks) q

theorem certified_shared_place_conflict_makes_the_actual_original_frame_unsatisfiable
    {Atom : Type} [DecidableEq Atom] {s : State} {seed : Model} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (atom : Atom → Ty) (inj : ∀ x y, atom x = atom y → x = y)
    (view : CapturedArrow → Option (ArrowViewCode Atom Common.Occurrence))
    (cert : ∀ k ∈ ks, ∀ v, view k = some v →
      encodeActualFiniteArrow atom v.meaning = authoredCanonicalValue540 seed.assignment k.before)
    (bad : checkKnownPlaces CapturedArrow.place view ks = .no)
    (table : List (List Common.Occurrence)) (q : SourceQuery) :
    checkOriginalSamePlaceAnswer s view table q = some .noModel ∧ ¬ ∃ m, ScopedFit s seed m := by
  have exactStatus := original_representative_status_is_checked_against_the_old_authored_values atom inj
    view ks seed cert
  unfold originalRepresentativeStatus at exactStatus
  rw [bad] at exactStatus
  have h := verified_same_place_value_conflict_produces_no_model_never_a_refutation (seed := seed)
    read exactStatus table q
  refine ⟨?_,h.2⟩
  unfold checkOriginalSamePlaceAnswer
  rw [read]
  exact (show checkedRepresentativeAnswer s table (originalRepresentativeStatus view ks) q = _ by
    unfold originalRepresentativeStatus
    rw [bad]
    exact h.1)

end Yulang.G21OriginalKind535.FixedEffect545
