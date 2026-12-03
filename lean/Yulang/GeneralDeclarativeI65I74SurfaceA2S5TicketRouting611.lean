import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PreparedEntry611

/-! Dispatch only on whether the unique ordinary root physically
wrote a where clause. An output match, a grant, or the source-side
accepted result never decides which original reader to invoke. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610

inductive Route where
  | direct
  | release
  deriving DecidableEq, Repr

def rootRoute (f : File) (s : Seat) : Option Route :=
  match atStmt f s.implOwner with
  | some (.impl d) => some (if d.whereClause.isSome then .release else .direct)
  | _ => none

theorem the_direct_ticket_reads_only_its_own_written_no_where_root
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {s : Seat} {t : ChildlessTicket}
    (auth : AuthoredFile b f) (call : CallAt f q c) (roster : rosterOriginal b q = some (p,[s]))
    (run : readChildlessTicket b q = some t) : rootRoute f s = some .direct := by
  obtain ⟨p',one,exact⟩ := a_checked_childless_ticket_has_its_exact_original_effect auth call
    (checking_childless_ticket_recomputes_original_effect.mpr run)
  have seat : t.post.root.seat = s :=
    (List.cons.inj (Prod.mk.inj (Option.some.inj (one.symm.trans roster))).2).1
  obtain ⟨d,atRow,_,absent⟩ := exact.result.exactRoot.source
  have hit : atStmt f t.post.root.seat.implOwner = some (.impl d) := by simp [atStmt,atRow]
  rw [seat] at hit
  simp [rootRoute,hit,absent]

theorem the_release_ticket_reads_only_its_own_written_where_root
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {s : Seat} {t : ReleaseTicket}
    (auth : AuthoredFile b f) (call : CallAt f q c) (roster : rosterOriginal b q = some (p,[s]))
    (run : readReleaseTicket b q = some t) : rootRoute f s = some .release := by
  obtain ⟨p',ss,ready,exactRoster,exact⟩ := a_checked_release_has_exact_original_trace_and_fitted_post_writes
    auth call (release_ticket_recomputes_from_the_original_file.mpr run)
  obtain ⟨w,row,_,demand,_,_,_,_,_,_,_⟩ := exact.post.original.settled.clause
  obtain ⟨other,pre,_,_,_,receipt,_⟩ := demand
  let seat := t.post.plan.child.input.child.demand.parent
  have one : rosterOriginal b q = some (p',[seat]) := by
    have same : ss = [seat] := (exact_roster_is_singleton_iff_unique_authored_seat exactRoster seat).mpr pre.root.only
    rw [←same]
    exact ready
  have which : seat = s := (List.cons.inj (Prod.mk.inj (Option.some.inj (one.symm.trans roster))).2).1
  obtain ⟨d,atRow,uses⟩ := receipt.body
  have hit : atStmt f seat.implOwner = some (.impl d) := by simp [atStmt,atRow,seat]
  rw [which] at hit
  simp [rootRoute,hit,uses]

/-- The one dispatch may fail. In particular a failed child or late
mismatch is not evidence to try the direct branch. -/
def routedPair (b : ByteArray) (q : Nat) (f : File) (s : Seat) : Option (Report × I116.FileWire) := do
  let anchor ← f.rows[q]?
  let .call c := anchor.value | none
  match rootRoute f s with
  | none => none
  | some .direct =>
    let t ← readChildlessTicket b q
    some (reportAt anchor c ⟨t.root,none⟩ t.after,wireOfChildlessTicket f c t)
  | some .release =>
    let t ← readReleaseTicket b q
    some (reportAt anchor c t.pick t.after,wireFromTicket f c t)

theorem actual_root_routing_preserves_every_report_and_wire
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {s : Seat}
    (auth : AuthoredFile b f) (call : CallAt f q c) (roster : rosterOriginal b q = some (p,[s])) :
    routedPair b q f s = pairFromTickets b f q := by
  obtain ⟨anchor,atAnchor,tag⟩ := original_call_has_its_written_anchor call
  cases direct : readChildlessTicket b q with
  | none =>
    cases release : readReleaseTicket b q with
    | none =>
      cases r : rootRoute f s with
      | none => simp [routedPair,pairFromTickets,atAnchor,tag,r,direct,release]
      | some kind => cases kind <;> simp [routedPair,pairFromTickets,atAnchor,tag,r,direct,release]
    | some t =>
      have route := the_release_ticket_reads_only_its_own_written_where_root auth call roster release
      simp [routedPair,pairFromTickets,atAnchor,tag,route,direct,release]
  | some t =>
    have route := the_direct_ticket_reads_only_its_own_written_no_where_root auth call roster direct
    have release := direct_read_forces_no_release_read auth call direct
    simp [routedPair,pairFromTickets,atAnchor,tag,route,direct,release]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
