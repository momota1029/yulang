import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootScanViews614

/-! Adopt the proven root receipt only through the original indexed-byte
entry. Once the existing write path supplies a result, the one original
implementation scan is shared by child selection and the wire marks.
Neither proved reference, output check, nor K2 is changed. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610 Routed611 OnePrep612 RoleScan613
open SurfaceA1Goal570 (Located)

def directPairWithRootScan (q : Nat) (x : IndexedEntry) (origin : Entry) (anchor : Located Stmt) (entries : List Entry) :
    Option (Report × I116.FileWire) := do
  let e := x.entry
  let p := e.before
  let f := p.origins.file
  let result ← directWriteOnePrep q p
  let .accepted ⟨root,none⟩ after := outcomeWithGivenRoot e origin entries | none
  if childlessEffectLink f result root after then
    let t : ChildlessTicket := ⟨result,root,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
    some (reportAt anchor e.call ⟨root,none⟩ after,wireDirectWithScan e.call t entries)
  else none

def releasePairWithRootScan (q : Nat) (x : IndexedEntry) (origin : Entry) (anchor : Located Stmt) (entries : List Entry) :
    Option (Report × I116.FileWire) := do
  let e := x.entry
  let p := e.before
  let f := p.origins.file
  let result ← bothWritesOnePrep q p
  let .accepted pick after := outcomeWithGivenRoot e origin entries | none
  if releaseLink f result pick after then
    let t : ReleaseTicket := ⟨result,pick,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
    some (reportAt anchor e.call pick after,wireReleaseWithScan e.call t entries)
  else none

def pairWithCachedRootScan (q : Nat) (x : IndexedEntry) (entries : List Entry) : Option (Report × I116.FileWire) := do
  let e := x.entry
  let f := e.before.origins.file
  let anchor ← f.rows[q]?
  let origin ← readRootEntryAtSeat f e.root
  match routeAtWrittenEntry origin with
  | .direct => directPairWithRootScan q x origin anchor entries
  | .release => releasePairWithRootScan q x origin anchor entries

theorem direct_root_scan_keeps_the_complete_report_wire_or_refusal
    {b : ByteArray} {q : Nat} {x : IndexedEntry} {origin : Entry} (read : readIndexedEntry b q = some x)
    (atRoot : readRootEntryAtSeat x.entry.before.origins.file x.entry.root = some origin)
    (anchor : Located Stmt) :
    directPairWithRootScan q x origin anchor (scanAuthored x.entry.before.origins.file) =
      (do
        let t ← directTicketIndexed q x
        some (reportAt anchor x.entry.call ⟨t.root,none⟩ t.after,
          wireOfChildlessTicket x.entry.before.origins.file x.entry.call t)) := by
  simp only [directPairWithRootScan,directTicketIndexed,
    the_root_used_for_dispatch_also_keeps_the_same_outcome read atRoot,same_direct_wire_including_all_marks_and_destinations]
  cases written : directWriteOnePrep q x.entry.before with
  | none => simp
  | some result =>
    simp only [Bind.bind,Option.bind_some]
    split <;> simp_all
    split <;> simp_all

theorem release_root_scan_keeps_the_complete_report_wire_or_refusal
    {b : ByteArray} {q : Nat} {x : IndexedEntry} {origin : Entry} (read : readIndexedEntry b q = some x)
    (atRoot : readRootEntryAtSeat x.entry.before.origins.file x.entry.root = some origin)
    (anchor : Located Stmt) :
    releasePairWithRootScan q x origin anchor (scanAuthored x.entry.before.origins.file) =
      (do
        let t ← releaseTicketIndexed q x
        some (reportAt anchor x.entry.call t.pick t.after,
          wireFromTicket x.entry.before.origins.file x.entry.call t)) := by
  simp only [releasePairWithRootScan,releaseTicketIndexed,
    the_root_used_for_dispatch_also_keeps_the_same_outcome read atRoot,
    same_release_wire_including_both_ordered_mark_tapes_and_destinations]
  cases written : bothWritesOnePrep q x.entry.before with
  | none => simp
  | some result =>
    simp only [Bind.bind,Option.bind_some]
    split <;> simp_all
    split <;> simp_all

theorem root_scan_dispatch_preserves_every_indexed_result
    {b : ByteArray} {q : Nat} {x : IndexedEntry} {entries : List Entry}
    (read : readIndexedEntry b q = some x)
    (exactEntries : entries = scanAuthored x.entry.before.origins.file) :
    pairWithCachedRootScan q x entries = pairIndexed q x := by
  subst entries
  obtain ⟨a,oldrow,_,_,_⟩ := indexed_original_role_pins_the_same_authored_root_impl_entry read
  have row := (indexed_root_entry_at_the_cached_ordinal_is_the_original_entry read).trans oldrow
  have route : rootRoute x.entry.before.origins.file x.entry.root = some (routeAtWrittenEntry a) := by
    rw [←route_from_the_same_entry_looks_at_the_same_original_where_flag,row]
    rfl
  simp only [pairWithCachedRootScan,pairIndexed,row,route,Bind.bind,Option.bind_some,
    direct_root_scan_keeps_the_complete_report_wire_or_refusal read row,
    release_root_scan_keeps_the_complete_report_wire_or_refusal read row] <;> cases routeAtWrittenEntry a <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
