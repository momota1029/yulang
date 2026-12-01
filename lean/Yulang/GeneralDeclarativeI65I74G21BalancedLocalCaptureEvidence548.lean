import Yulang.GeneralDeclarativeI65I74G21LocalEvidenceCounterfit548
import Yulang.GeneralDeclarativeI65I74G21ExactAnswerIndependence547

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open Yulang.G21OriginalKind535.SharedPlace546

structure PreparedBalancedLocalCapture (s : State) (seed : Model) where
  views : List AuthoredNominal
  recover : recoverBalancedWrittenCaptures s.current.visible = some views
  frame : PreparedLocalCaptureFrame (withWrittenViews s views) seed

def prepareBalancedLocalCapture (s : State) (seed : Model)
    (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed.assignment k)) :
    Option (PreparedBalancedLocalCapture s seed) :=
  match yes : recoverBalancedWrittenCaptures s.current.visible with
  | none => none
  | some views =>
    (prepareLocalCaptureFrame (withWrittenViews s views) seed offer).map
      (fun p => ⟨views,yes,p⟩)

def answerBalancedLocalCapture {s : State} {seed : Model}
    (p : PreparedBalancedLocalCapture s seed) (depth : Nat) (q : SourceQuery) : Option Answer :=
  answerPreparedLocalCapture p.frame depth q

theorem the_balanced_local_certificates_answer_the_original_source_without_a_separate_table
    {s : State} {seed : Model} (p : PreparedBalancedLocalCapture s seed)
    (depth : Nat) (q : SourceQuery)
    (seedOk : Fits (retainedValueSeedFrame543 (withWrittenViews s p.views) p.frame.kept) seed)
    (resolves : p.frame.groundCheck depth ≠ .unknown) :
    HasExactOriginalAnswer s seed q (answerBalancedLocalCapture p depth q) := by
  apply a_certified_exact_answer_can_be_transported_back_across_visible_permutation s p.views
    (fun _ => (balanced_source_recovery_preserves_the_exact_multiset_and_feeds_the_existing_parser p.recover).1.mem_iff)
    seed q
  exact a_prepared_locally_certified_frame_answers_only_for_the_actual_old_source p.frame depth q seedOk resolves

theorem the_balanced_materialized_model_fits_the_source_before_any_reordering
    {s : State} {seed m : Model} (p : PreparedBalancedLocalCapture s seed)
    (depth : Nat) (q : SourceQuery)
    (seedOk : Fits (retainedValueSeedFrame543 (withWrittenViews s p.views) p.frame.kept) seed)
    (got : materializePreparedLocalCapture p.frame depth q = some m) :
    ScopedFit s seed m ∧ m.nativeSyntax = seed.nativeSyntax ∧ ¬ sourceQueryHolds q m := by
  obtain ⟨fit,sameSyntax,bad⟩ := every_materialized_local_evidence_counterfit_is_an_actual_original_fit
    p.frame depth q seedOk got
  exact ⟨(the_recovered_balanced_bundle_preserves_an_actual_old_fit_exactly p.recover seed m).mpr fit,
    sameSyntax,bad⟩

def answerOriginalWithBalancedLocalEvidence (s : State) (seed : Model)
    (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed.assignment k))
    (depth : Nat) (q : SourceQuery) : Option Answer := do
  let p ← prepareBalancedLocalCapture s seed offer
  answerBalancedLocalCapture p depth q

theorem failed_balanced_evidence_preparation_does_not_falsely_classify_the_original_source
    {s : State} {seed : Model}
    (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed.assignment k))
    (depth : Nat) (q : SourceQuery)
    (failed : prepareBalancedLocalCapture s seed offer = none) :
    answerOriginalWithBalancedLocalEvidence s seed offer depth q = none := by
  unfold answerOriginalWithBalancedLocalEvidence
  rw [failed]
  rfl

end Yulang.G21OriginalKind535.FixedEffect545
