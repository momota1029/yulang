import Yulang.GeneralDeclarativeI65I74G21FindCertifiedBinding549
import Yulang.GeneralDeclarativeI65I74G21PreparedCaptureAnswerIndependence548

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)

theorem collection_from_certified_presentations_checks_every_same_original_binder
    (db : ResolvedBindingDatabase) (payloads : Nat → Option GroundPayloadCode)
    {seed : AuthoredAssignment541} (agree : db.AgreesWith seed)
    (payloadOK : groundedValueFrame payloads seed) (ks : List CapturedArrow) :
    (∃ es, collectLocalCaptureEvidence
      (findCertifiedBindingPresentation db payloads agree payloadOK) ks = some es) ↔
      ∀ k ∈ ks, ∃ e ∈ db, e.1 = k.valueName ∧ MatchesResolvedBinding payloads e.2 k := by
  rw [all_written_pairs_can_be_collected_exactly_when_each_has_support_evidence]
  exact ⟨fun ex k h => (the_certified_search_succeeds_exactly_when_an_authentic_closed_presentation_exists
      db payloads agree payloadOK k).mp (ex k h),
    fun ex k h => (the_certified_search_succeeds_exactly_when_an_authentic_closed_presentation_exists
      db payloads agree payloadOK k).mpr (ex k h)⟩

def prepareFromCertifiedPresentations (s : State) (seed : Model)
    (db : ResolvedBindingDatabase) (payloads : Nat → Option GroundPayloadCode)
    (agree : db.AgreesWith seed.assignment) (payloadOK : groundedValueFrame payloads seed.assignment) :
    Option (PreparedBalancedLocalCapture s seed) :=
  prepareBalancedLocalCapture s seed (findCertifiedBindingPresentation db payloads agree payloadOK)

def answerFromCertifiedPresentations (s : State) (seed : Model)
    (db : ResolvedBindingDatabase) (payloads : Nat → Option GroundPayloadCode)
    (agree : db.AgreesWith seed.assignment) (payloadOK : groundedValueFrame payloads seed.assignment)
    (d : Nat) (q : SourceQuery) : Option Answer := do
  let p ← prepareFromCertifiedPresentations s seed db payloads agree payloadOK
  answerBalancedLocalCapture p d q

theorem separately_certified_presentations_cannot_change_a_resolved_original_verdict
    {s : State} {seed : Model} {db other : ResolvedBindingDatabase}
    {pay alt : Nat → Option GroundPayloadCode}
    {ok : db.AgreesWith seed.assignment} {ok' : other.AgreesWith seed.assignment}
    {pok : groundedValueFrame pay seed.assignment} {pok' : groundedValueFrame alt seed.assignment}
    {p r : PreparedBalancedLocalCapture s seed}
    (chosen : prepareFromCertifiedPresentations s seed db pay ok pok = some p)
    (alternative : prepareFromCertifiedPresentations s seed other alt ok' pok' = some r)
    (d e : Nat) (goal : SourceQuery)
    (pSeed : Fits (retainedValueSeedFrame543 (withWrittenViews s p.views) p.frame.kept) seed)
    (rSeed : Fits (retainedValueSeedFrame543 (withWrittenViews s r.views) r.frame.kept) seed)
    (pReady : p.frame.groundCheck d ≠ .unknown) (rReady : r.frame.groundCheck e ≠ .unknown) :
    answerFromCertifiedPresentations s seed db pay ok pok d goal =
    answerFromCertifiedPresentations s seed other alt ok' pok' e goal := by
  unfold answerFromCertifiedPresentations
  rw [chosen,alternative]
  exact exact_balanced_local_answers_do_not_depend_on_the_certified_preprocessed_view
    p r d e goal pSeed rSeed pReady rReady

theorem changing_only_an_original_seed_row_does_not_change_its_quantified_fitting_models
    (s : State) (seed other m : Model) (same : remainValues seed.assignment other.assignment) :
    ScopedFit s seed m ↔ ScopedFit s other m := by
  constructor
  · rintro ⟨fit,retained⟩
    exact ⟨fit,fun n => (same n).symm.trans (retained n)⟩
  · rintro ⟨fit,retained⟩
    exact ⟨fit,fun n => (same n).trans (retained n)⟩

theorem two_exact_verdicts_in_the_same_original_value_frame_agree_without_an_equality_of_free_rows
    (s : State) (seed other : Model) (goal : SourceQuery) {a b : Option Answer}
    (same : remainValues seed.assignment other.assignment) (ha : HasExactOriginalAnswer s seed goal a)
    (hb : HasExactOriginalAnswer s other goal b) :
    a = b := by
  apply there_is_only_one_exact_decision_for_an_actual_original_query s seed goal ha
  have eq : ScopedFit s other = ScopedFit s seed := by
    funext m
    exact propext (changing_only_an_original_seed_row_does_not_change_its_quantified_fitting_models
      s seed other m same).symm
  simpa only [HasExactOriginalAnswer,eq] using hb

end Yulang.G21OriginalKind535.FixedEffect545
