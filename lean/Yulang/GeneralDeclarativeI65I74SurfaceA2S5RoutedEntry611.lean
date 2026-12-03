import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CachedTicket611
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5LegacyBoundary610
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalByteReplay610

/-! Both publicly tested interfaces take bytes and a call occurrence.
No claim about the unchecked use of PreparedEntry as an input. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610

def evaluatePair (b : ByteArray) (q : Nat) : Option (Report × I116.FileWire) := do
  let e ← readPreparedEntry b q
  pairWithEntry b q e

def checkPhysical (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  decide (evaluatePair b q = some (r,w))

def checkLegacy (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match readPreparedEntry b q with
  | none => false
  | some e =>
    match pairWithEntry b q e with
    | none => false
    | some (r',w') => decide (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w') &&
      Legacy.legacySideChecks e.before.origins.file q w

theorem routed_physical_is_observationally_equal_on_all_byte_inputs
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    checkPhysical b q r w = checkOriginalBytes b q r w := by
  rw [checkPhysical,checkOriginalBytes,←prepared_entry_projects_exactly_to_the_old_lowerer]
  cases entry : readPreparedEntry b q with
  | none => simp [evaluatePair,entry]
  | some e => simp [evaluatePair,entry,each_authentic_entry_gives_exactly_the_original_pair entry,
      PreparedEntry.packet,packetForPrepared]

def checkLegacyBytesReference (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match lowerOriginalPacket b q with
  | none => false
  | some p => Legacy.checkLegacyView b p.original q r w

theorem routed_legacy_is_observationally_equal_on_all_byte_inputs
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    checkLegacy b q r w = checkLegacyBytesReference b q r w := by
  rw [checkLegacyBytesReference,←prepared_entry_projects_exactly_to_the_old_lowerer]
  cases entry : readPreparedEntry b q with
  | none => simp [checkLegacy,entry]
  | some e => simp [checkLegacy,entry,each_authentic_entry_gives_exactly_the_original_pair entry,
      PreparedEntry.packet,packetForPrepared,Legacy.checkLegacyView] <;> rfl

theorem routed_physical_certification_recovers_authorship_and_physical_evidence
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    checkPhysical b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        ExactPhysicalFileEvidence b f q c p r w := by
  rw [routed_physical_is_observationally_equal_on_all_byte_inputs]
  exact untrusted_original_bytes_iff_recovered_authored_call_and_exact_physical_evidence

theorem legacy_original_file_entry_agrees_with_routed_legacy_bytes
    {f : File} {q : Nat} {c : Call} {r : Report} {w : I116.FileWire}
    (sc : SyntaxScope f) (call : CallAt f q c) :
    I116.checkOriginalFile Legacy.frozenWitnessRunner f q r w = checkLegacy f.text.toByteArray q r w := by
  rw [routed_legacy_is_observationally_equal_on_all_byte_inputs]
  change (match lowerOriginalPacket f.text.toByteArray q with
    | none => false | some p => Legacy.checkLegacyView p.original.text.toByteArray p.original p.occurrence r w) =
      checkLegacyBytesReference f.text.toByteArray q r w
  cases lower : lowerOriginalPacket f.text.toByteArray q with
  | none => simp [checkLegacyBytesReference,lower]
  | some p =>
    obtain ⟨_,_,_,_,_,src,_,_⟩ := successful_original_packet_has_the_exact_live_prewrite_context
      (authored_scope_has_exact_range sc) call lower
    simp [checkLegacyBytesReference,lower,src.1,src.2.1]

theorem routed_legacy_certification_keeps_the_unchanged_file_evidence_iff
    {f : File} {q : Nat} {c : Call} {r : Report} {w : I116.FileWire}
    (sc : SyntaxScope f) (call : CallAt f q c) :
    checkLegacy f.text.toByteArray q r w = true ↔
      ∃ p, lowerOriginalPacket f.text.toByteArray q = some p ∧ I116.ExactFileEvidence f q c p r w := by
  rw [←legacy_original_file_entry_agrees_with_routed_legacy_bytes sc call]
  exact Legacy.frozen_witness_file_entry_recomputes_the_actual_prepared_original sc call

theorem routed_physical_refuses_cross_occurrence_report_reuse
    {b : ByteArray} {q q' : Nat} {r : Report} {w w' : I116.FileWire}
    (different : q ≠ q') (genuine : checkPhysical b q r w = true) :
    checkPhysical b q' r w' = false := by
  rw [routed_physical_is_observationally_equal_on_all_byte_inputs] at genuine ⊢
  exact one_report_cannot_replay_between_distinct_occurrences_in_the_same_original_bytes different genuine

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
