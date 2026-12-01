import Yulang.GeneralDeclarativeI65I74G21FiniteResolvedBindings549
import Yulang.GeneralDeclarativeI65I74G21BalancedLocalCaptureEvidence548

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)

def offerFiniteResolvedBindings (db : ResolvedBindingDatabase) (payloads : Nat → Option GroundPayloadCode)
    {seed : AuthoredAssignment541} (agree : db.AgreesWith seed)
    (payloadOK : groundedValueFrame payloads seed) (k : CapturedArrow) :
    Option (LocalCaptureEvidence seed k) :=
  offerResolvedArrowBinding (uniqueResolvedBinding db) payloads
    (unique_finite_binding_lookup_preserves_the_actual_fixed_value db agree) payloadOK k

theorem the_finite_binding_supply_covers_every_written_pair_exactly_in_its_closed_fragment
    (db : ResolvedBindingDatabase) (payloads : Nat → Option GroundPayloadCode)
    {seed : AuthoredAssignment541} (agree : db.AgreesWith seed)
    (payloadOK : groundedValueFrame payloads seed) (ks : List CapturedArrow) :
    (∃ es, collectLocalCaptureEvidence (offerFiniteResolvedBindings db payloads agree payloadOK) ks = some es) ↔
    ∀ k ∈ ks, ∃ b, namedBindings db k.valueName = [(k.valueName,b)] ∧ MatchesResolvedBinding payloads b k := by
  rw [all_written_pairs_can_be_collected_exactly_when_each_has_support_evidence]
  constructor
  · intro h k mem
    obtain ⟨b,ready,cert⟩ :=
      (offering_resolved_syntax_yields_evidence_exactly_for_the_matching_closed_binding (uniqueResolvedBinding db)
        payloads (unique_finite_binding_lookup_preserves_the_actual_fixed_value db agree) payloadOK k).mp (h k mem)
    exact ⟨b,(a_unique_resolved_binding_is_exactly_one_record_for_the_original_binder db k.valueName b).mp ready,cert⟩
  · intro h k mem
    obtain ⟨b,ready,cert⟩ := h k mem
    exact (offering_resolved_syntax_yields_evidence_exactly_for_the_matching_closed_binding (uniqueResolvedBinding db)
      payloads (unique_finite_binding_lookup_preserves_the_actual_fixed_value db agree) payloadOK k).mpr
      ⟨b,(a_unique_resolved_binding_is_exactly_one_record_for_the_original_binder db k.valueName b).mpr ready,cert⟩

def prepareOriginalResolvedCapture (s : State) (seed : Model) (db : ResolvedBindingDatabase)
    (payloads : Nat → Option GroundPayloadCode) (agree : db.AgreesWith seed.assignment)
    (payloadOK : groundedValueFrame payloads seed.assignment) :
    Option (PreparedBalancedLocalCapture s seed) :=
  prepareBalancedLocalCapture s seed (offerFiniteResolvedBindings db payloads agree payloadOK)

def answerOriginalResolvedCapture (s : State) (seed : Model) (db : ResolvedBindingDatabase)
    (payloads : Nat → Option GroundPayloadCode) (agree : db.AgreesWith seed.assignment)
    (payloadOK : groundedValueFrame payloads seed.assignment) (depth : Nat) (q : SourceQuery) :
    Option Answer := do
  let p ← prepareOriginalResolvedCapture s seed db payloads agree payloadOK
  answerBalancedLocalCapture p depth q

theorem resolved_binding_answers_are_exact_for_the_unmodified_original_model_problem
    {s : State} {seed : Model} {db : ResolvedBindingDatabase} {payloads : Nat → Option GroundPayloadCode}
    {agree : db.AgreesWith seed.assignment} {payloadOK : groundedValueFrame payloads seed.assignment}
    {p : PreparedBalancedLocalCapture s seed}
    (prepared : prepareOriginalResolvedCapture s seed db payloads agree payloadOK = some p)
    (d : Nat) (q : SourceQuery)
    (seedOk : Fits (retainedValueSeedFrame543 (withWrittenViews s p.views) p.frame.kept) seed)
    (ready : p.frame.groundCheck d ≠ .unknown) :
    HasExactOriginalAnswer s seed q (answerOriginalResolvedCapture s seed db payloads agree payloadOK d q) := by
  unfold answerOriginalResolvedCapture
  rw [prepared]
  exact the_balanced_local_certificates_answer_the_original_source_without_a_separate_table p d q seedOk ready

theorem unresolved_original_preparation_is_unclassified_rather_than_no_model
    {s : State} {seed : Model} {db : ResolvedBindingDatabase} {payloads : Nat → Option GroundPayloadCode}
    {agree : db.AgreesWith seed.assignment} {payloadOK : groundedValueFrame payloads seed.assignment}
    (failed : prepareOriginalResolvedCapture s seed db payloads agree payloadOK = none)
    (d : Nat) (q : SourceQuery) :
    answerOriginalResolvedCapture s seed db payloads agree payloadOK d q = none := by
  unfold answerOriginalResolvedCapture
  rw [failed]
  rfl

end Yulang.G21OriginalKind535.FixedEffect545
