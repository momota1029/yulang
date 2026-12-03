import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RosterPreparation616
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RankedControls615

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RosterShare616

open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610 Routed611 OnePrep612 RoleScan613 RootReuse614 RankShare615

def evalSourceRoster616 (b : ByteArray) (q : Nat) : Option (Report × I116.FileWire) := do
  let (x,entries) ← readSourceRosterEntry616 b q
  pairWithCachedRootScan q x entries

def physicalSourceRoster616 (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  decide (evalSourceRoster616 b q = some (r,w))

def legacySourceRoster616 (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match readSourceRosterEntry616 b q with
  | none => false
  | some (x,entries) =>
    match pairWithCachedRootScan q x entries with
    | none => false
    | some (r',w') => decide (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w') &&
      Legacy.legacySideChecks x.entry.before.origins.file q w

theorem source_roster_preserves_every_ranked_complete_report_and_ordered_wire
    (b : ByteArray) (q : Nat) : evalSourceRoster616 b q = evalRanked615 b q := by
  simp only [evalSourceRoster616,evalRanked615,
    source_roster_entry_equals_the_original_ranked_entry_on_all_bytes] <;> rfl

theorem source_roster_keeps_the_oldest_original_file_pair
    (b : ByteArray) (q : Nat) : evalSourceRoster616 b q = originalPairEntry b q :=
  (source_roster_preserves_every_ranked_complete_report_and_ordered_wire b q).trans
    (the_ranked_entry_is_exactly_the_independent_old_canonical_pair b q)

theorem roster_physical_gate_preserves_every_claim
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    physicalSourceRoster616 b q r w = physicalRanked615 b q r w := by
  simp only [physicalSourceRoster616,physicalRanked615,
    source_roster_preserves_every_ranked_complete_report_and_ordered_wire]

theorem roster_legacy_gate_preserves_every_claim
    (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) :
    legacySourceRoster616 b q r w = legacyRanked615 b q r w := by
  simp only [legacySourceRoster616,legacyRanked615,
    source_roster_entry_equals_the_original_ranked_entry_on_all_bytes] <;> rfl

theorem roster_physical_gate_recovers_authored_file_and_all_written_slots
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    physicalSourceRoster616 b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        ExactPhysicalFileEvidence b f q c p r w := by
  rw [roster_physical_gate_preserves_every_claim]
  exact the_ranked_physical_gate_recovers_the_original_file_and_exact_slots

theorem roster_legacy_gate_recovers_authored_file_and_frozen_legacy_evidence
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    legacySourceRoster616 b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        I116.ExactFileEvidence f q c p r w := by
  rw [roster_legacy_gate_preserves_every_claim]
  exact the_ranked_legacy_gate_recovers_the_same_original_frozen_evidence

theorem roster_gate_keeps_real_original_one_and_two_write_acceptance :
    (∃ r w, physicalSourceRoster616 Childless.Examples.actualDirect609.text.toByteArray 4 r w = true) ∧
    (∃ r w, physicalSourceRoster616 positive.text.toByteArray 11 r w = true) := by
  simpa only [roster_physical_gate_preserves_every_claim] using
    ranked_gate_has_real_original_one_and_two_write_positive_calls

theorem roster_gates_reject_reports_from_a_different_written_call
    {b : ByteArray} {q q' : Nat} {r : Report} {w w' : I116.FileWire} (distinct : q ≠ q') :
    (physicalSourceRoster616 b q r w = true → physicalSourceRoster616 b q' r w' = false) ∧
      (legacySourceRoster616 b q r w = true → legacySourceRoster616 b q' r w' = false) := by
  simpa only [roster_physical_gate_preserves_every_claim,roster_legacy_gate_preserves_every_claim] using
    ranked_gates_reject_a_report_from_a_different_authored_call (b := b) (r := r) (w := w) (w' := w') distinct

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RosterShare616
