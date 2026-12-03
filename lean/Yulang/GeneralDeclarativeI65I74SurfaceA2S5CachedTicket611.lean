import Yulang.GeneralDeclarativeI65I74SurfaceA2S5SharedWrites611

/-! Reuse the entry's actual prepared metadata at the final ticket
packaging step as well as the physical write stages. The original
recursive guard and sole-child read still come from the original bytes. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610

def childlessTicketWithEntry (b : ByteArray) (q : Nat) (e : PreparedEntry) :
    Option ChildlessTicket := do
  let result ← directWriteUsing b q e.before
  let p := e.before
  let f := p.origins.file
  let .accepted ⟨root,none⟩ after := I116.sourceOutcome f e.call | none
  if childlessEffectLink f result root after then
    return ⟨result,root,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
  else none

def releaseTicketWithEntry (b : ByteArray) (q : Nat) (e : PreparedEntry) :
    Option ReleaseTicket := do
  let result ← bothWritesUsing b q e.before
  let p := e.before
  let f := p.origins.file
  let .accepted pick after := I116.sourceOutcome f e.call | none
  if releaseLink f result pick after then
    return ⟨result,pick,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
  else none

theorem reusing_entry_does_not_change_the_actual_childless_ticket
    {b : ByteArray} {q : Nat} {e : PreparedEntry} (entry : readPreparedEntry b q = some e) :
    childlessTicketWithEntry b q e = readChildlessTicket b q := by
  obtain ⟨_,call,ready⟩ := read_prepared_entry_recovers_its_written_call_and_singleton_roster entry
  change atStmt e.before.origins.file q = some (.call e.call) at call
  rw [childlessTicketWithEntry,shared_direct_write_is_the_actual_direct_write ready]
  cases read : readDirectResult b q <;>
    simp [readChildlessTicket,read,ready,call] <;> rfl

theorem reusing_entry_does_not_change_the_actual_release_ticket
    {b : ByteArray} {q : Nat} {e : PreparedEntry} (entry : readPreparedEntry b q = some e) :
    releaseTicketWithEntry b q e = readReleaseTicket b q := by
  obtain ⟨_,call,ready⟩ := read_prepared_entry_recovers_its_written_call_and_singleton_roster entry
  change atStmt e.before.origins.file q = some (.call e.call) at call
  rw [releaseTicketWithEntry,shared_parent_write_is_the_actual_two_row_post_write_read ready]
  cases read : readParentAfterWrite b q <;>
    simp [readReleaseTicket,read,ready,call] <;> rfl

def pairWithEntry (b : ByteArray) (q : Nat) (e : PreparedEntry) : Option (Report × I116.FileWire) := do
  let f := e.before.origins.file
  let anchor ← f.rows[q]?
  match rootRoute f e.root with
  | none => none
  | some .direct =>
    let t ← childlessTicketWithEntry b q e
    some (reportAt anchor e.call ⟨t.root,none⟩ t.after,wireOfChildlessTicket f e.call t)
  | some .release =>
    let t ← releaseTicketWithEntry b q e
    some (reportAt anchor e.call t.pick t.after,wireFromTicket f e.call t)

theorem each_authentic_entry_gives_exactly_the_original_pair
    {b : ByteArray} {q : Nat} {e : PreparedEntry} (entry : readPreparedEntry b q = some e) :
    pairWithEntry b q e = pairFromTickets b e.before.origins.file q := by
  obtain ⟨auth,call,ready⟩ := read_prepared_entry_recovers_its_written_call_and_singleton_roster entry
  have reduction := actual_root_routing_preserves_every_report_and_wire auth call ready
  rw [←reduction]
  obtain ⟨anchor,atAnchor,tag⟩ := original_call_has_its_written_anchor call
  cases r : rootRoute e.before.origins.file e.root with
  | none => simp [pairWithEntry,routedPair,r,atAnchor,tag]
  | some kind =>
    cases kind <;> simp [pairWithEntry,routedPair,r,atAnchor,tag,
      reusing_entry_does_not_change_the_actual_childless_ticket entry,
      reusing_entry_does_not_change_the_actual_release_ticket entry]

theorem a_successfully_prepared_entry_has_exactly_one_route
    {b : ByteArray} {q : Nat} {e : PreparedEntry} (entry : readPreparedEntry b q = some e) :
    ∃ route, rootRoute e.before.origins.file e.root = some route := by
  obtain ⟨auth,call,ready⟩ := read_prepared_entry_recovers_its_written_call_and_singleton_roster entry
  obtain ⟨other,seats,roster,ex⟩ :=
    unchanged_scoped_s5_original_list_roster_holds b e.before.origins.file q e.call auth call
  obtain ⟨same,order⟩ := Prod.mk.inj (Option.some.inj (roster.symm.trans ready))
  subst other
  subst seats
  have seat := (ex.membership e.root).mp (by simp)
  obtain ⟨_,decl,_,_,written,_,_,_,_,_⟩ := seat
  cases w : decl.whereClause with
  | none => exact ⟨.direct,by simp [rootRoute,written,w]⟩
  | some _ => exact ⟨.release,by simp [rootRoute,written,w]⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
