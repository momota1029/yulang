import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoleTickets613

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610 Routed611 OnePrep612

def evaluateIndexed (b : ByteArray) (q : Nat) : Option (Report × I116.FileWire) := do
  let x ← readIndexedEntry b q
  pairIndexed q x

def checkPhysicalIndexed (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  decide (evaluateIndexed b q = some (r,w))

def checkLegacyIndexed (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match readIndexedEntry b q with
  | none => false
  | some x =>
    match pairIndexed q x with
    | none => false
    | some (r',w') => decide (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w') &&
      Legacy.legacySideChecks x.entry.before.origins.file q w

theorem indexed_byte_entry_is_exact_for_all_bytes_and_occurrences (b : ByteArray) (q : Nat) :
    evaluateIndexed b q = evaluateOnce b q := by
  have old := indexed_entry_keeps_exactly_the_old_prepared_entry b q
  cases h : readIndexedEntry b q with
  | none =>
    rw [h] at old
    simp [evaluateIndexed,evaluateOnce,h,←old]
  | some x =>
    rw [h] at old
    simp [evaluateIndexed,evaluateOnce,h,←old,indexed_pair_preserves_every_observed_report_and_wire_field h]

theorem indexed_entry_keeps_oldest_canonical_report_and_wire (b : ByteArray) (q : Nat) :
    evaluateIndexed b q = originalPairEntry b q :=
  (indexed_byte_entry_is_exact_for_all_bytes_and_occurrences b q).trans
    (once_prepared_entry_preserves_oldest_canonical_file_observations b q)

theorem indexed_physical_check_accepts_exactly_the_same_claims
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    checkPhysicalIndexed b q r w = checkPhysicalOnce b q r w := by
  simp only [checkPhysicalIndexed,checkPhysicalOnce,indexed_byte_entry_is_exact_for_all_bytes_and_occurrences]

theorem indexed_legacy_check_accepts_exactly_the_same_claims
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    checkLegacyIndexed b q r w = checkLegacyOnce b q r w := by
  have old := indexed_entry_keeps_exactly_the_old_prepared_entry b q
  cases h : readIndexedEntry b q with
  | none =>
    rw [h] at old
    simp [checkLegacyIndexed,checkLegacyOnce,h,←old]
  | some x =>
    rw [h] at old
    simp [checkLegacyIndexed,checkLegacyOnce,h,←old,indexed_pair_preserves_every_observed_report_and_wire_field h] <;> rfl

theorem indexed_physical_gate_recovers_the_original_file_and_exact_slots
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    checkPhysicalIndexed b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        ExactPhysicalFileEvidence b f q c p r w := by
  rw [indexed_physical_check_accepts_exactly_the_same_claims]
  exact once_prepared_physical_check_still_certifies_the_original_bytes_and_slots

theorem indexed_legacy_gate_recovers_the_original_frozen_evidence
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    checkLegacyIndexed b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        I116.ExactFileEvidence f q c p r w := by
  rw [indexed_legacy_check_accepts_exactly_the_same_claims]
  exact once_prepared_legacy_check_still_certifies_the_frozen_evidence_on_original_bytes

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
