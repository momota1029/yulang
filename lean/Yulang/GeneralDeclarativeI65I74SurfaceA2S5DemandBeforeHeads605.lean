import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectComplete605

/-! Serialize the exactly written where demand before touching any
child-head roster. This is a boundary for the future K2 root gate;
it does not return a verdict or alter the first-inspection runner. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.DemandGate
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (key itemType)

def readOriginalDemand (b : ByteArray) (q : Nat) : Option (Option Demand) := do
  let (_,seats) ← rosterOriginal b q
  match seats with
  | [s] => do
    let (target,row) ← readUniqueRootOriginal b q
    if target != s then none else
      match row.declaration.requirements with
      | [] => some none
      | [cl] => do
        let [.var bind] := cl.arguments | none
        let [out] := cl.outputs | none
        if bind != key s.implOwner then none else
        return some ⟨q,s,cl.role,bind,itemType q,cl.id,out.id⟩
      | _ => none
  | _ => some none

def ExactBeforeHeads (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (ss : List Seat) : Option Demand → Prop
  | none => (∀ s, ss ≠ [s]) ∨
      ∃ s row impl, ss = [s] ∧ PreInspectionSource b f q c p s row ∧
        atStmt f s.implOwner = some (.impl impl) ∧ impl.whereClause = none
  | some d => ss = [d.parent] ∧ ∃ w, WrittenDemand b f q c p d w

/-- A written demand is independent of whether it has any candidate
child head, any true head mark, or any matching associated output. -/
def ScopedOriginalDemandBeforeHeads605 : Prop :=
  ∀ (b : ByteArray) (f : File) (q : Nat) (c : Call),
    AuthoredFile b f → CallAt f q c →
    ∃ p ss d, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      readOriginalDemand b q = some d ∧ ExactBeforeHeads b f q c p ss d

theorem unchanged_scoped_original_demand_before_heads_holds :
    ScopedOriginalDemandBeforeHeads605 := by
  intro b f q c auth call
  obtain ⟨p,ss,roster,exactRoster⟩ := unchanged_scoped_s5_original_list_roster_holds b f q c auth call
  by_cases one : ∃ s : Seat, ss = [s]
  · obtain ⟨s,rfl⟩ := one
    have ok := roster_file_checker_requires_the_exact_ordered_computation.mpr ⟨p,roster⟩
    obtain ⟨_,r,read,_⟩ := checked_singleton_original_roster_supplies_preinspection_source auth call ok
    obtain ⟨other,orr,source⟩ := scoped_original_unique_root_supplies_one_preinspection_source auth call read
    have id : p = other := congrArg Prod.fst (Option.some.inj (roster.symm.trans orr))
    subst other
    rcases source.root.writtenBoundary with ⟨d,rowAt,noWhere,requirements,_⟩ | ⟨w,whereReceipt⟩
    · have ins : atStmt f s.implOwner = some (.impl d) := by simp [atStmt,rowAt]
      exact ⟨p,[s],none,roster,exactRoster,by simp [readOriginalDemand,roster,read,requirements],
        Or.inr ⟨s,r,d,rfl,source,ins,noWhere⟩⟩
    · obtain ⟨d,cl,out,_,_,stamp,req,args,outs,_,index⟩ :=
        exact_written_child_receipt_yields_its_actual_demand_stamp source whereReceipt
      exact ⟨p,[s],some d,roster,exactRoster,by simp [readOriginalDemand,roster,read,index,req,args,outs],
        index.symm ▸ ⟨rfl,w,index ▸ stamp⟩⟩
  · have notSingle : ∀ s, ss ≠ [s] := fun s h => one ⟨s,h⟩
    refine ⟨p,ss,none,roster,exactRoster,?_,Or.inl notSingle⟩
    cases ss with
    | nil => simp [readOriginalDemand,roster]
    | cons a as =>
      cases as with
      | nil => exact False.elim (notSingle a rfl)
      | cons p rest => simp [readOriginalDemand,roster]


/-- Pre-head root read of an actually authored demand, with a distinct
non-demand result. No child matching, field following, or return test. -/
def readOriginalDemandRoot (b : ByteArray) (q : Nat) : Option (Option (Demand × OuterRead)) := do
  let demand ← readOriginalDemand b q
  match demand with
  | none => return none
  | some d =>
    let (p,_) ← rosterOriginal b q
    let h ← readPreparedOuter p q
    return some (d,h)

/-- Even an empty child roster does not obstruct the pre-head root
observation. It uses the original prepared item and exact where. -/
theorem reached_original_demand_supplies_its_actual_prehead_root
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {d : Demand}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (read : readOriginalDemand b q = some (some d)) :
    ∃ p ss w outer, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      ss = [d.parent] ∧ WrittenDemand b f q c p d w ∧
      readOriginalDemandRoot b q = some (some (d,outer)) ∧ ExactOuter f q c p outer := by
  obtain ⟨p,ss,result,roster,exactRoster,ran,written⟩ :=
    unchanged_scoped_original_demand_before_heads_holds b f q c auth call
  have eq := Option.some.inj (ran.symm.trans read)
  subst result
  obtain ⟨single,w,demand⟩ := written
  have physical := demand
  obtain ⟨row,source,_,_,_,_,_⟩ := physical
  obtain ⟨outer,readOuter,exactOuter⟩ := first_outer_head_runner_reads_actual_prepared_original_item
    source.prepared exactRoster.prepared
  exact ⟨p,ss,w,outer,roster,exactRoster,single,demand,
    by simp [readOriginalDemandRoot,read,roster,readOuter],exactOuter⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.DemandGate
