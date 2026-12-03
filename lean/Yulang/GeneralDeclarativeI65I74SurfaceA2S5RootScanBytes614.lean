import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootScanRoute614
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootScanPreparation614

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610 Routed611 OnePrep612 RoleScan613

def evaluateRootScan (b : ByteArray) (q : Nat) : Option (Report × I116.FileWire) := do
  let (x,entries) ← readIndexedWithSharedEntries b q
  pairWithCachedRootScan q x entries

def checkPhysicalRootScan (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  decide (evaluateRootScan b q = some (r,w))

def checkLegacyRootScan (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match readIndexedWithSharedEntries b q with
  | none => false
  | some (x,entries) =>
    match pairWithCachedRootScan q x entries with
    | none => false
    | some (r',w') => decide (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w') &&
      Legacy.legacySideChecks x.entry.before.origins.file q w

theorem cached_real_root_and_single_scan_equal_the_old_entry_on_every_byte_input
    (b : ByteArray) (q : Nat) : evaluateRootScan b q = evaluateIndexed b q := by
  cases h : readIndexedEntry b q with
  | none => simp [evaluateRootScan,evaluateIndexed,every_byte_entry_retains_exactly_its_original_indexed_entry_and_single_scan,h]
  | some x => simp [evaluateRootScan,evaluateIndexed,every_byte_entry_retains_exactly_its_original_indexed_entry_and_single_scan,h,root_scan_dispatch_preserves_every_indexed_result h rfl]

theorem cached_original_root_keeps_the_oldest_canonical_report_and_wire (b : ByteArray) (q : Nat) :
    evaluateRootScan b q = originalPairEntry b q :=
  (cached_real_root_and_single_scan_equal_the_old_entry_on_every_byte_input b q).trans
    (indexed_entry_keeps_oldest_canonical_report_and_wire b q)

theorem cached_root_physical_gate_preserves_all_claims
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    checkPhysicalRootScan b q r w = checkPhysicalIndexed b q r w := by
  simp only [checkPhysicalRootScan,checkPhysicalIndexed,
    cached_real_root_and_single_scan_equal_the_old_entry_on_every_byte_input]

theorem cached_root_legacy_gate_preserves_all_claims
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    checkLegacyRootScan b q r w = checkLegacyIndexed b q r w := by
  cases h : readIndexedEntry b q with
  | none => simp [checkLegacyRootScan,checkLegacyIndexed,every_byte_entry_retains_exactly_its_original_indexed_entry_and_single_scan,h]
  | some x => simp [checkLegacyRootScan,checkLegacyIndexed,every_byte_entry_retains_exactly_its_original_indexed_entry_and_single_scan,h,root_scan_dispatch_preserves_every_indexed_result h rfl] <;> rfl

theorem cached_root_physical_gate_recovers_the_original_file_and_exact_slots
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    checkPhysicalRootScan b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        ExactPhysicalFileEvidence b f q c p r w := by
  rw [cached_root_physical_gate_preserves_all_claims]
  exact indexed_physical_gate_recovers_the_original_file_and_exact_slots

theorem cached_root_legacy_gate_recovers_the_same_original_frozen_evidence
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    checkLegacyRootScan b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        I116.ExactFileEvidence f q c p r w := by
  rw [cached_root_legacy_gate_preserves_all_claims]
  exact indexed_legacy_gate_recovers_the_original_frozen_evidence

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
