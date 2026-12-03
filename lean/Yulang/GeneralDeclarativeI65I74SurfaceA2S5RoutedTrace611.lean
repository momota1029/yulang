import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoutedEntry611

/-! A structural accounting of the two top-level ticket branches.
The list is a record of the chosen route, not a CPU-time measure
or a count of rereads inside the unchanged source guards. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610

def originalPairEntry (b : ByteArray) (q : Nat) : Option (Report × I116.FileWire) := do
  let p ← lowerOriginalPacket b q
  pairFromTickets b p.original q

theorem routed_pair_entry_preserves_raw_addresses_steps_and_every_other_field
    (b : ByteArray) (q : Nat) : evaluatePair b q = originalPairEntry b q := by
  rw [originalPairEntry,←prepared_entry_projects_exactly_to_the_old_lowerer]
  cases entry : readPreparedEntry b q with
  | none => simp [evaluatePair,entry]
  | some e => simp [evaluatePair,entry,each_authentic_entry_gives_exactly_the_original_pair entry,
      PreparedEntry.packet,packetForPrepared]

def branchVisits (b : ByteArray) (q : Nat) : List Route :=
  match readPreparedEntry b q with
  | none => []
  | some e => (rootRoute e.before.origins.file e.root).toList

theorem absent_original_packet_visits_no_ticket_branch
    {b : ByteArray} {q : Nat} (none : lowerOriginalPacket b q = none) :
    branchVisits b q = [] := by
  rw [←prepared_entry_projects_exactly_to_the_old_lowerer] at none
  cases entry : readPreparedEntry b q with
  | none => simp [branchVisits,entry]
  | some e => simp [entry] at none

theorem genuine_original_packet_visits_exactly_one_ticket_branch
    {b : ByteArray} {q : Nat} {p : Packet} (hit : lowerOriginalPacket b q = some p) :
    ∃ r, branchVisits b q = [r] := by
  rw [←prepared_entry_projects_exactly_to_the_old_lowerer] at hit
  cases entry : readPreparedEntry b q with
  | none => simp [entry] at hit
  | some e =>
    obtain ⟨r,success⟩ := a_successfully_prepared_entry_has_exactly_one_route entry
    exact ⟨r, by simp [branchVisits,entry,success]⟩

theorem routed_entry_visits_at_most_one_ticket_branch (b : ByteArray) (q : Nat) :
    (branchVisits b q).length ≤ 1 := by
  cases lower : lowerOriginalPacket b q with
  | none => simp [absent_original_packet_visits_no_ticket_branch lower]
  | some p =>
    obtain ⟨_,rfl'⟩ := genuine_original_packet_visits_exactly_one_ticket_branch lower
    simp [rfl']

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
