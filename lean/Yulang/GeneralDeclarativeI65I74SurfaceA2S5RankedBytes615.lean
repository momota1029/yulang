import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RankedPrepare615
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootScanBytes614

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RankShare615
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610 Routed611 OnePrep612 RoleScan613 RootReuse614

def evalRanked615 (b : ByteArray) (q : Nat) : Option (Report × I116.FileWire) := do
  let (x,entries) ← readRankedEntry615 b q
  pairWithCachedRootScan q x entries

def physicalRanked615 (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  decide (evalRanked615 b q = some (r,w))

def legacyRanked615 (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match readRankedEntry615 b q with
  | none => false
  | some (x,entries) =>
    match pairWithCachedRootScan q x entries with
    | none => false
    | some (r',w') => decide (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w') &&
      Legacy.legacySideChecks x.entry.before.origins.file q w

theorem rank_reuse_preserves_complete_ordered_report_and_wire_on_every_input
    (b : ByteArray) (q : Nat) : evalRanked615 b q = evaluateRootScan b q := by
  simp only [evalRanked615,evaluateRootScan,ranked_entry_is_exactly_the_C614_entry]

theorem the_ranked_entry_is_exactly_the_independent_old_canonical_pair (b : ByteArray) (q : Nat) :
    evalRanked615 b q = originalPairEntry b q :=
  (rank_reuse_preserves_complete_ordered_report_and_wire_on_every_input b q).trans
    (cached_original_root_keeps_the_oldest_canonical_report_and_wire b q)

theorem the_ranked_physical_checker_keeps_every_claim
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    physicalRanked615 b q r w = checkPhysicalRootScan b q r w := by
  simp only [physicalRanked615,checkPhysicalRootScan,
    rank_reuse_preserves_complete_ordered_report_and_wire_on_every_input]

theorem the_ranked_legacy_checker_keeps_every_claim
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    legacyRanked615 b q r w = checkLegacyRootScan b q r w := by
  simp only [legacyRanked615,checkLegacyRootScan,ranked_entry_is_exactly_the_C614_entry] <;> rfl

theorem the_ranked_physical_gate_recovers_the_original_file_and_exact_slots
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    physicalRanked615 b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        ExactPhysicalFileEvidence b f q c p r w := by
  rw [the_ranked_physical_checker_keeps_every_claim]
  exact cached_root_physical_gate_recovers_the_original_file_and_exact_slots

theorem the_ranked_legacy_gate_recovers_the_same_original_frozen_evidence
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    legacyRanked615 b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        I116.ExactFileEvidence f q c p r w := by
  rw [the_ranked_legacy_checker_keeps_every_claim]
  exact cached_root_legacy_gate_recovers_the_same_original_frozen_evidence

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RankShare615
