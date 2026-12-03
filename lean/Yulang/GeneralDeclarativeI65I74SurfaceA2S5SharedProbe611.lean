import Yulang.GeneralDeclarativeI65I74SurfaceA2S5TicketRouting611

/-! Keep the original K2 calculation and the actual recursive root
and field observation. Only the ordinary fallback payload and exact
child row are reread from the already prepared original table. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless PostOutput Packet609 Canonical610
open SurfaceA1Goal570 (key itemType)
open PreHead PreHead.Ground DemandGate

def rosterFromPrepared (p : Prepared) (q : Nat) : Option (List Seat) := do
  let f := p.origins.file
  let .call c ← atStmt f q | none
  return collect f c p.declarations

theorem prepared_roster_lookup_is_its_original_candidate_list
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    rosterFromPrepared p q = some ss := by
  unfold rosterOriginal at ready
  cases prep : prepareOriginal b q with
  | none => simp [prep] at ready
  | some x =>
    cases site : atStmt x.origins.file q with
    | none => simp [prep,site] at ready
    | some stmt =>
      cases stmt <;> simp [prep,site] at ready
      obtain ⟨rfl,rfl⟩ := ready
      simp [rosterFromPrepared,site]

def ordinaryProbeUsing (p : Prepared) (q : Nat) : Option Trace := do
  let ss ← rosterFromPrepared p q
  match ss with
  | [root] =>
    let row ← p.declarations[root.ordinal]?
    match row.declaration.requirements with
    | [] => some (.noWrittenWhere root)
    | [cl] => do
      let [.var binder] := cl.arguments | none
      let [out] := cl.outputs | none
      if binder != key root.implOwner then none else
      let d : Demand := ⟨q,root,cl.role,binder,itemType q,cl.id,out.id⟩
      let possible := collectChildHeads p.declarations cl.role
      if possible.isEmpty then some (.noChildHead d) else do
        let observed ← readPreparedOuter p q
        return .inspected d observed (possible.map fun (i,j,h) =>
          ⟨i,j,h,compareOuter observed h⟩)
    | _ => none
  | _ => some .noUniqueRoot

theorem shared_ordinary_probe_preserves_the_actual_original_trace
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    ordinaryProbeUsing p q = runOriginal b q := by
  have roster := prepared_roster_lookup_is_its_original_candidate_list ready
  cases ss with
  | nil => simp [ordinaryProbeUsing,runOriginal,ready,roster]
  | cons s tail =>
    cases tail with
    | cons t rest => simp [ordinaryProbeUsing,runOriginal,ready,roster]
    | nil =>
      cases row : p.declarations[s.ordinal]? <;>
        simp [ordinaryProbeUsing,runOriginal,ready,roster,
          readUniqueRootOriginal,readSeatOriginal,row] <;> rfl

def guardedProbeUsing (b : ByteArray) (q : Nat) (p : Prepared) : Option GuardedOutcome := do
  let check ← checkRoot b q
  match check with
  | some true => do
    let some (d,seen) ← readOriginalDemandRoot b q | none
    let some step ← readField b q | none
    return .stopsAtRecursiveRoot d seen step
  | none | some false =>
    let old ← ordinaryProbeUsing p q
    return .ordinaryProbe old

theorem shared_guard_preserves_the_k2_stop_and_every_ordinary_trace
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    guardedProbeUsing b q p = guardOriginalFirstProbe b q := by
  rw [guardedProbeUsing,shared_ordinary_probe_preserves_the_actual_original_trace ready]
  cases bit : checkRoot b q with
  | none => simp [guardOriginalFirstProbe,bit]
  | some b =>
    cases b with
    | none => simp [guardOriginalFirstProbe,bit]
    | some flag => cases flag <;> simp [guardOriginalFirstProbe,bit] <;> rfl

def soleChildUsing (b : ByteArray) (q : Nat) (p : Prepared) : Option ChildReceipt := do
  let .ordinaryProbe (.inspected d h@(.named _ _ _) attempts) ← guardedProbeUsing b q p | none
  let [a] := attempts.filter Attempt.affirmed | none
  let row ← p.declarations[a.implOrdinal]?
  if row.source == a.implOwner then some ⟨d,h,a,row⟩ else none

theorem shared_sole_child_lookup_preserves_the_exact_original_typed_row
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    soleChildUsing b q p = readSoleOrdinaryChild b q := by
  rw [soleChildUsing,shared_guard_preserves_the_k2_stop_and_every_ordinary_trace ready]
  cases check : guardOriginalFirstProbe b q with
  | none => simp [readSoleOrdinaryChild,check]
  | some branch =>
    cases branch with
    | stopsAtRecursiveRoot d o step => simp [readSoleOrdinaryChild,check]
    | ordinaryProbe t =>
      cases t <;> simp [readSoleOrdinaryChild,check]
      rename_i d h attempts
      cases h <;> simp
      cases marks : attempts.filter Attempt.affirmed with
      | nil => simp
      | cons a tail => cases tail <;> simp [ready] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Routed611
