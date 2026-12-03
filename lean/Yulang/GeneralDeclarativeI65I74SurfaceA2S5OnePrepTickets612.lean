import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OnePrepWrites612

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610 Routed611

def directTicketOnePrep (q : Nat) (e : PreparedEntry) :
    Option ChildlessTicket := do
  let result ← directWriteOnePrep q e.before
  let p := e.before
  let f := p.origins.file
  let .accepted ⟨root,none⟩ after := I116.sourceOutcome f e.call | none
  if childlessEffectLink f result root after then
    return ⟨result,root,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
  else none

def releaseTicketOnePrep (q : Nat) (e : PreparedEntry) :
    Option ReleaseTicket := do
  let result ← bothWritesOnePrep q e.before
  let p := e.before
  let f := p.origins.file
  let .accepted pick after := I116.sourceOutcome f e.call | none
  if releaseLink f result pick after then
    return ⟨result,pick,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
  else none

def pairOnePrep (q : Nat) (e : PreparedEntry) : Option (Report × I116.FileWire) := do
  let f := e.before.origins.file
  let anchor ← f.rows[q]?
  match rootRoute f e.root with
  | none => none
  | some .direct =>
    let t ← directTicketOnePrep q e
    some (reportAt anchor e.call ⟨t.root,none⟩ t.after,wireOfChildlessTicket f e.call t)
  | some .release =>
    let t ← releaseTicketOnePrep q e
    some (reportAt anchor e.call t.pick t.after,wireFromTicket f e.call t)


theorem direct_ticket_with_shared_guard_keeps_the_exact_original_ticket
    {b : ByteArray} {q : Nat} {e : PreparedEntry} (entry : readPreparedEntry b q = some e) :
    directTicketOnePrep q e = childlessTicketWithEntry b q e := by
  have ready := (read_prepared_entry_recovers_its_written_call_and_singleton_roster entry).2.2
  simp only [directTicketOnePrep,childlessTicketWithEntry,same_directWriteOnePrep ready] <;> rfl

theorem release_ticket_with_shared_guard_keeps_the_exact_original_ticket
    {b : ByteArray} {q : Nat} {e : PreparedEntry} (entry : readPreparedEntry b q = some e) :
    releaseTicketOnePrep q e = releaseTicketWithEntry b q e := by
  have ready := (read_prepared_entry_recovers_its_written_call_and_singleton_roster entry).2.2
  simp only [releaseTicketOnePrep,releaseTicketWithEntry,same_bothWritesOnePrep ready] <;> rfl

theorem prep_only_pair_preserves_the_full_original_report_and_wire
    {b : ByteArray} {q : Nat} {e : PreparedEntry} (entry : readPreparedEntry b q = some e) :
    pairOnePrep q e = pairWithEntry b q e := by
  simp only [pairOnePrep,pairWithEntry,direct_ticket_with_shared_guard_keeps_the_exact_original_ticket entry,
    release_ticket_with_shared_guard_keeps_the_exact_original_ticket entry] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
