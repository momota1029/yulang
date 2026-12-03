import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoleIngress613
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OnePrepEntry612

/-! Reuse a real singleton role in the routed proof-of-evidence path.
The independent implementation enumeration and all its match, output,
and exact wire checks remain. No source rule is replaced. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610 Routed611 OnePrep612

def authoredHeadPickAtRole (f : File) (c : Call) (r : Role) : Option Pick := do
  let entries := I116.authoredEntries f
  let [root] := entries.filter (I116.appliesToReceiver r.name c.method) | none
  match root.declaration.whereClause with
  | none => some ⟨root,none⟩
  | some w =>
    match c.operand with
    | .recCall .. => none
    | .variant n _ =>
      let [leaf] := entries.filter (fun a =>
        a.declaration.role == w.role && a.declaration.head == .named n) | none
      some ⟨root,some leaf⟩

def authoredOutcomeAtRole (f : File) (c : Call) (r : Role) : Outcome :=
  match authoredHeadPickAtRole f c r with
  | none => .noPositiveTrace
  | some p => afterPick p

theorem actual_role_pick_retains_the_original_root_and_child_candidates
    {f : File} {c : Call} {i : Nat} {r : Role} (h : I116.eligibleRoles f c = [(i,r)]) :
    authoredHeadPickAtRole f c r = I116.sourceHeadPick f c := by
  simp [authoredHeadPickAtRole,I116.sourceHeadPick,h] <;> rfl

theorem indexed_entry_outcome_retains_the_original_positive_and_negative_results
    {b : ByteArray} {q : Nat} {x : IndexedEntry} (h : readIndexedEntry b q = some x) :
    authoredOutcomeAtRole x.entry.before.origins.file x.entry.call x.role =
      I116.sourceOutcome x.entry.before.origins.file x.entry.call := by
  unfold authoredOutcomeAtRole I116.sourceOutcome
  rw [actual_role_pick_retains_the_original_root_and_child_candidates
    (indexed_entry_reads_a_real_role_and_preserves_the_singleton_source_gate h).2.2] <;> rfl

def directTicketIndexed (q : Nat) (x : IndexedEntry) : Option ChildlessTicket := do
  let e := x.entry
  let result ← directWriteOnePrep q e.before
  let p := e.before
  let f := p.origins.file
  let .accepted ⟨root,none⟩ after := authoredOutcomeAtRole f e.call x.role | none
  if childlessEffectLink f result root after then
    return ⟨result,root,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
  else none

def releaseTicketIndexed (q : Nat) (x : IndexedEntry) : Option ReleaseTicket := do
  let e := x.entry
  let result ← bothWritesOnePrep q e.before
  let p := e.before
  let f := p.origins.file
  let .accepted pick after := authoredOutcomeAtRole f e.call x.role | none
  if releaseLink f result pick after then
    return ⟨result,pick,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
  else none

def pairIndexed (q : Nat) (x : IndexedEntry) : Option (Report × I116.FileWire) := do
  let e := x.entry
  let f := e.before.origins.file
  let anchor ← f.rows[q]?
  match rootRoute f e.root with
  | none => none
  | some .direct =>
    let t ← directTicketIndexed q x
    some (reportAt anchor e.call ⟨t.root,none⟩ t.after,wireOfChildlessTicket f e.call t)
  | some .release =>
    let t ← releaseTicketIndexed q x
    some (reportAt anchor e.call t.pick t.after,wireFromTicket f e.call t)

theorem indexed_direct_ticket_preserves_every_field
    {b : ByteArray} {q : Nat} {x : IndexedEntry} (h : readIndexedEntry b q = some x) :
    directTicketIndexed q x = directTicketOnePrep q x.entry := by
  simp only [directTicketIndexed,directTicketOnePrep,
    indexed_entry_outcome_retains_the_original_positive_and_negative_results h] <;> rfl

theorem indexed_release_ticket_preserves_every_field
    {b : ByteArray} {q : Nat} {x : IndexedEntry} (h : readIndexedEntry b q = some x) :
    releaseTicketIndexed q x = releaseTicketOnePrep q x.entry := by
  simp only [releaseTicketIndexed,releaseTicketOnePrep,
    indexed_entry_outcome_retains_the_original_positive_and_negative_results h] <;> rfl

theorem indexed_pair_preserves_every_observed_report_and_wire_field
    {b : ByteArray} {q : Nat} {x : IndexedEntry} (h : readIndexedEntry b q = some x) :
    pairIndexed q x = pairOnePrep q x.entry := by
  simp only [pairIndexed,pairOnePrep,indexed_direct_ticket_preserves_every_field h,
    indexed_release_ticket_preserves_every_field h] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
