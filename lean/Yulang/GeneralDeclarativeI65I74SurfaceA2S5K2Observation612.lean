import Yulang.GeneralDeclarativeI65I74SurfaceA2S5SharedProbe611

/-! Compute the original pre-head root once from the already solved
ordinary roster, and derive its physical field observation without
taking another roster. The outer Option is failure, the inner one
is a successful read having no demand or no step. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Routed611 PreHead DemandGate
open SurfaceA1Goal570 (key itemType returned)

def demandFromPrepared (p : Prepared) (q : Nat) : Option (Option Demand) := do
  let ss ← rosterFromPrepared p q
  match ss with
  | [s] => do
    let row ← p.declarations[s.ordinal]?
    match row.declaration.requirements with
    | [] => some none
    | [cl] => do
      let [.var bind] := cl.arguments | none
      let [out] := cl.outputs | none
      if bind != key s.implOwner then none else
      return some ⟨q,s,cl.role,bind,itemType q,cl.id,out.id⟩
    | _ => none
  | _ => some none

theorem prepared_demand_is_exactly_the_actual_demand_before_child_heads
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    demandFromPrepared p q = readOriginalDemand b q := by
  have roster := prepared_roster_lookup_is_its_original_candidate_list ready
  cases ss with
  | nil => simp [demandFromPrepared,readOriginalDemand,ready,roster]
  | cons s tail =>
    cases tail with
    | cons t rest => simp [demandFromPrepared,readOriginalDemand,ready,roster]
    | nil =>
      cases row : p.declarations[s.ordinal]? <;>
        simp [demandFromPrepared,readOriginalDemand,ready,roster,
          readUniqueRootOriginal,readSeatOriginal,row] <;> rfl

def rootFromPrepared (p : Prepared) (q : Nat) : Option (Option (Demand × OuterRead)) := do
  let hit ← demandFromPrepared p q
  match hit with
  | none => return none
  | some d =>
    let root ← readPreparedOuter p q
    return some (d,root)

theorem prepared_root_is_the_actual_original_demand_root
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    rootFromPrepared p q = readOriginalDemandRoot b q := by
  rw [rootFromPrepared,prepared_demand_is_exactly_the_actual_demand_before_child_heads ready]
  cases d : readOriginalDemand b q with
  | none => simp [readOriginalDemandRoot,d]
  | some v => cases v <;> simp [readOriginalDemandRoot,d,ready]

def fieldAtObservedRoot (p : Prepared) : Option (Demand × OuterRead) → Option (Option Payload.Step)
  | some (_,seen@(.recordRoot i l _ _)) => do
    let step ← Payload.readAt (layoutFor p.scheme i) l (bottomParams (returned i)).1 seen [.left,.left]
    return some step
  | _ => some none

structure RootObservation where
  root : Option (Option (Demand × OuterRead))
  field : Option (Option Payload.Step)
  deriving DecidableEq, Repr

/-- The outer failure of a field reconstruction does not erase a
successfully observed root. Returning both projections is deliberate. -/
def observeUsing (p : Prepared) (q : Nat) : RootObservation :=
  let root := rootFromPrepared p q
  ⟨root,root.bind (fieldAtObservedRoot p)⟩

theorem shared_root_observation_projects_to_the_actual_original_root
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    (observeUsing p q).root = readOriginalDemandRoot b q :=
  prepared_root_is_the_actual_original_demand_root ready

theorem shared_field_observation_projects_to_the_actual_original_field
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    (observeUsing p q).field = readField b q := by
  simp only [observeUsing,prepared_root_is_the_actual_original_demand_root ready]
  cases root : readOriginalDemandRoot b q with
  | none => simp [readField,root]
  | some reached =>
    cases reached with
    | none => simp [readField,root,fieldAtObservedRoot]
    | some pair =>
      obtain ⟨d,o⟩ := pair
      cases o <;> simp [readField,root,fieldAtObservedRoot,ready]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
