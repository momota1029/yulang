import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OnePrepTickets612
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoutedLegacyBytes611

/-! Only the public byte entry prepares a file. The post-boundary
operations take the already prepared context and use neither a raw
caller Packet nor any independently supplied head, field, or bit. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610 Routed611

def evaluateOnce (b : ByteArray) (q : Nat) : Option (Report × I116.FileWire) := do
  let entry ← readPreparedEntry b q
  pairOnePrep q entry

def checkPhysicalOnce (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  decide (evaluateOnce b q = some (r,w))

def checkLegacyOnce (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match readPreparedEntry b q with
  | none => false
  | some e =>
    match pairOnePrep q e with
    | none => false
    | some (r',w') => decide (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w') &&
      Legacy.legacySideChecks e.before.origins.file q w

theorem once_prepared_entry_preserves_all_byte_pairs (b : ByteArray) (q : Nat) :
    evaluateOnce b q = evaluatePair b q := by
  cases read : readPreparedEntry b q with
  | none => simp [evaluateOnce,evaluatePair,read]
  | some e => simp [evaluateOnce,evaluatePair,read,prep_only_pair_preserves_the_full_original_report_and_wire read]

theorem once_prepared_entry_preserves_oldest_canonical_file_observations (b : ByteArray) (q : Nat) :
    evaluateOnce b q = originalPairEntry b q :=
  (once_prepared_entry_preserves_all_byte_pairs b q).trans
    (routed_pair_entry_preserves_raw_addresses_steps_and_every_other_field b q)

theorem once_prepared_physical_check_is_observationally_identical
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    checkPhysicalOnce b q r w = checkPhysical b q r w := by
  simp only [checkPhysicalOnce,checkPhysical,once_prepared_entry_preserves_all_byte_pairs]

theorem once_prepared_legacy_check_is_observationally_identical
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    checkLegacyOnce b q r w = checkLegacy b q r w := by
  cases read : readPreparedEntry b q with
  | none => simp [checkLegacyOnce,checkLegacy,read]
  | some e => simp only [checkLegacyOnce,checkLegacy,read,
      prep_only_pair_preserves_the_full_original_report_and_wire read] <;> rfl

theorem once_prepared_physical_check_still_certifies_the_original_bytes_and_slots
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    checkPhysicalOnce b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        ExactPhysicalFileEvidence b f q c p r w := by
  rw [once_prepared_physical_check_is_observationally_identical]
  exact routed_physical_certification_recovers_authorship_and_physical_evidence

theorem once_prepared_legacy_check_still_certifies_the_frozen_evidence_on_original_bytes
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    checkLegacyOnce b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        I116.ExactFileEvidence f q c p r w := by
  rw [once_prepared_legacy_check_is_observationally_identical]
  exact routed_legacy_certification_recovers_a_real_authored_call_from_untrusted_bytes

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
