import Yulang.GeneralDeclarativeI65I74SurfaceA2S5AuthoredScan614
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoleRootReceipt613

/-! These views all read the same exact original implementation list.
The root is read by the receipt from the actual byte entry. The whole
child candidate list and both mark tapes still have their old use. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput RoleScan613 Routed611

def routeAtWrittenEntry (a : Entry) : Route :=
  if a.declaration.whereClause.isSome then .release else .direct

theorem route_from_the_same_entry_looks_at_the_same_original_where_flag (f : File) (s : Seat) :
    (readRootEntryAtSeat f s).map routeAtWrittenEntry = rootRoute f s := by
  cases hit : f.rows[s.implOwner]? with
  | none => simp [readRootEntryAtSeat,rootRoute,atStmt,hit]
  | some row =>
    cases tag : row.value <;> simp [readRootEntryAtSeat,rootRoute,atStmt,hit,tag,routeAtWrittenEntry]

def pickWithGivenRoot (e : Routed611.PreparedEntry) (root : Entry) (entries : List Entry) : Option Pick := do
  match root.declaration.whereClause with
  | none => some ⟨root,none⟩
  | some w =>
    match e.call.operand with
    | .recCall .. => none
    | .variant n _ =>
      let [child] := entries.filter (fun a =>
        a.declaration.role == w.role && a.declaration.head == .named n) | none
      some ⟨root,some child⟩

def pickWithOriginalScan (x : IndexedEntry) (entries : List Entry) : Option Pick := do
  let e := x.entry
  let root ← readRootEntryAtSeat e.before.origins.file e.root
  pickWithGivenRoot e root entries

theorem one_scan_keeps_the_root_pick_and_full_child_uniqueness_test (x : IndexedEntry) :
    pickWithOriginalScan x (scanAuthored x.entry.before.origins.file) = pickFromIndexedRoot x := by
  simp only [pickWithOriginalScan,pickWithGivenRoot,pickFromIndexedRoot,authored_scan_preserves_all_original_rows_ordinals_and_spans] <;> rfl

def outcomeWithOriginalScan (x : IndexedEntry) (entries : List Entry) : Outcome :=
  match pickWithOriginalScan x entries with
  | none => .noPositiveTrace
  | some p => afterPick p

theorem actual_indexed_root_and_scan_keep_the_same_source_outcome
    {b : ByteArray} {q : Nat} {x : IndexedEntry} (read : readIndexedEntry b q = some x) :
    outcomeWithOriginalScan x (scanAuthored x.entry.before.origins.file) =
      authoredOutcomeAtRole x.entry.before.origins.file x.entry.call x.role := by
  have first : outcomeWithOriginalScan x (scanAuthored x.entry.before.origins.file) = outcomeFromIndexedRoot x := by
    rw [outcomeWithOriginalScan,one_scan_keeps_the_root_pick_and_full_child_uniqueness_test,outcomeFromIndexedRoot] <;> rfl
  exact first.trans ((indexed_root_outcome_keeps_post_write_equality_and_refusal read).trans
    (indexed_entry_outcome_retains_the_original_positive_and_negative_results read).symm)

def outcomeWithGivenRoot (e : Routed611.PreparedEntry) (root : Entry) (entries : List Entry) : Outcome :=
  match pickWithGivenRoot e root entries with
  | none => .noPositiveTrace
  | some p => afterPick p

theorem the_root_used_for_dispatch_also_keeps_the_same_outcome
    {b : ByteArray} {q : Nat} {x : IndexedEntry} {root : Entry}
    (read : readIndexedEntry b q = some x)
    (row : readRootEntryAtSeat x.entry.before.origins.file x.entry.root = some root) :
    outcomeWithGivenRoot x.entry root (scanAuthored x.entry.before.origins.file) =
      authoredOutcomeAtRole x.entry.before.origins.file x.entry.call x.role := by
  have eq := actual_indexed_root_and_scan_keep_the_same_source_outcome read
  simpa only [outcomeWithOriginalScan,pickWithOriginalScan,row,Bind.bind,Option.bind_some,outcomeWithGivenRoot] using eq

def orderedRootMarks (entries : List Entry) (role method : String) : List (Nat × Bool) :=
  entries.filterMap fun e => if e.declaration.role == role
    then some (e.ordinal,I116.appliesToReceiver role method e) else none

def orderedChildMarks (entries : List Entry) (c : Call) (root : Entry) : List (Nat × Bool) :=
  match root.declaration.whereClause,c.operand with
  | some cl,.variant n _ => entries.filterMap fun e =>
      if e.declaration.role == cl.role then some (e.ordinal,e.declaration.head == .named n) else none
  | _,_ => []

def wireDirectWithScan (c : Call) (t : ChildlessTicket) (entries : List Entry) : I116.FileWire :=
  let root := t.root
  let slots := match t.post.action with | .noOutput => [] | .literal _ writer _ _ => [writer.id]
  ⟨⟨0,root.ordinal,none,orderedRootMarks entries root.declaration.role c.method,
      [],slots.zip t.after.writes,t.after.steps⟩,t.rawAddresses,t.rawSteps⟩

def wireReleaseWithScan (c : Call) (t : ReleaseTicket) (entries : List Entry) : I116.FileWire :=
  let root := t.pick.root
  ⟨⟨0,root.ordinal,t.pick.child.map Entry.ordinal,
    orderedRootMarks entries root.declaration.role c.method,orderedChildMarks entries c root,
    [t.post.plan.child.outputSlot,t.post.parentSlot].zip t.after.writes,t.after.steps⟩,
    t.rawAddresses,t.rawSteps⟩

theorem same_direct_wire_including_all_marks_and_destinations
    (f : File) (c : Call) (t : ChildlessTicket) :
    wireDirectWithScan c t (scanAuthored f) = wireOfChildlessTicket f c t := by
  rw [authored_scan_preserves_all_original_rows_ordinals_and_spans]
  rfl

theorem same_release_wire_including_both_ordered_mark_tapes_and_destinations
    (f : File) (c : Call) (t : ReleaseTicket) :
    wireReleaseWithScan c t (scanAuthored f) = wireFromTicket f c t := by
  rw [authored_scan_preserves_all_original_rows_ordinals_and_spans]
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
