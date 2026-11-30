import Yulang.GeneralDeclarativeI65I74G21CollectAuthoredCaptureEvidence548
import Yulang.GeneralDeclarativeI65I74G21AnswerFromActualGroundSeed547

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom)
open Yulang.G21OriginalKind535.SharedPlace546

structure PreparedLocalCaptureFrame (s : State) (seed : Model) where
  captures : List CapturedArrow
  ordinary : List UnionRowConstraint541
  kept : List (Atom Nat)
  evidence : List (CertifiedLocalCapture seed.assignment)
  sourceReads : sharedBundleFrameData s = some (captures,ordinary,kept)
  evidenceMatches : evidence.map Sigma.fst = captures

def prepareLocalCaptureFrame (s : State) (seed : Model)
    (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed.assignment k)) :
    Option (PreparedLocalCaptureFrame s seed) :=
  match source : sharedBundleFrameData s with
  | none => none
  | some (ks,cs,kept) =>
    match receive : collectLocalCaptureEvidence offer ks with
    | none => none
    | some entries =>
      some ⟨ks,cs,kept,entries,source,
        collecting_effect_evidence_preserves_every_written_capture_in_its_existing_order offer ks entries receive⟩

def PreparedLocalCaptureFrame.table {s : State} {seed : Model} (p : PreparedLocalCaptureFrame s seed) :
    List (List Common.Occurrence) := packedLocalSupportTable p.evidence

theorem prepared_source_evidence_certifies_all_its_absolute_effect_slots
    {s : State} {seed : Model} (p : PreparedLocalCaptureFrame s seed) :
    knownCapturedEffects seed.assignment (supportRows p.table) 0 p.captures := by
  rw [← p.evidenceMatches]
  exact assembling_certified_local_pairs_yields_all_actual_fixed_effect_facts seed.assignment p.evidence

def answerPreparedLocalCapture {s : State} {seed : Model} (p : PreparedLocalCaptureFrame s seed)
    (depth : Nat) (q : SourceQuery) : Option Answer :=
  answerFromActualGroundSeed s seed depth p.table q

theorem a_prepared_locally_certified_frame_answers_only_for_the_actual_old_source
    {s : State} {seed : Model} (p : PreparedLocalCaptureFrame s seed)
    (depth : Nat) (q : SourceQuery)
    (seedOk : Fits (retainedValueSeedFrame543 s p.kept) seed)
    (resolves : frameGroundSlotComparison (finiteCodesFromActualValues depth seed.assignment)
      p.table 0 p.captures ≠ .unknown) :
    (answerPreparedLocalCapture p depth q = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
    (answerPreparedLocalCapture p depth q = some .implied ↔ (∃ m, ScopedFit s seed m) ∧
      ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
    (answerPreparedLocalCapture p depth q = some .refuted ↔
      ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) :=
  an_actual_seed_needs_no_separately_supplied_ground_type_oracle p.sourceReads depth p.table q
    (prepared_source_evidence_certifies_all_its_absolute_effect_slots p) seedOk resolves

def answerWithLocalCaptureEvidence (s : State) (seed : Model)
    (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed.assignment k))
    (depth : Nat) (q : SourceQuery) : Option Answer := do
  let p ← prepareLocalCaptureFrame s seed offer
  answerPreparedLocalCapture p depth q

theorem a_missing_capture_certificate_never_becomes_a_no_model_answer
    {s : State} {seed : Model}
    (offer : (k : CapturedArrow) → Option (LocalCaptureEvidence seed.assignment k))
    (d : Nat) (q : SourceQuery)
    (missing : prepareLocalCaptureFrame s seed offer = none) :
    answerWithLocalCaptureEvidence s seed offer d q = none := by
  unfold answerWithLocalCaptureEvidence
  rw [missing]
  rfl

end Yulang.G21OriginalKind535.FixedEffect545
