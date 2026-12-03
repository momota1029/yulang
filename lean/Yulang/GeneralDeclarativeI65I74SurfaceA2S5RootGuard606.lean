import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootComplete606

/-! Install the already-proved local root criterion in front of the
old ordinary first-read observer. Neither branch chooses a dictionary
or makes an associated-type write. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open DemandGate Payload

inductive GuardedOutcome where
  | stopsAtRecursiveRoot (demand : Demand) (observed : OuterRead) (field : Payload.Step)
  | ordinaryProbe (prior : Trace)
  deriving DecidableEq, Repr

def guardOriginalFirstProbe (b : ByteArray) (q : Nat) : Option GuardedOutcome := do
  let check ← checkRoot b q
  match check with
  | some true => do
    let some (d,seen) ← readOriginalDemandRoot b q | none
    let some step ← readField b q | none
    return .stopsAtRecursiveRoot d seen step
  | none | some false =>
    let old ← runOriginal b q
    return .ordinaryProbe old

def ExactGuardedOutcome (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (ss : List Seat) (reached : Option (Demand × OuterRead)) (flag : Option Bool) :
    GuardedOutcome → Prop
  | .ordinaryProbe t =>
    flag ≠ some true ∧ runOriginal b q = some t ∧ ExactFirstInspection b f q c p ss t ∧
    ExactRootDecision b f q c p ss reached flag
  | .stopsAtRecursiveRoot got seen field =>
    match reached,flag with
    | some (d,h),some true =>
      got = d ∧ seen = h ∧
      (∃ i l entry port, seen = .recordRoot i l entry port) ∧
      readField b q = some (some field) ∧
      ExactRootDecision b f q c p ss (some (d,h)) (some true)
    | _,_ => False

/-- Stop the scoped ordinary root case before any ordinary child
candidate scan, or preserve the unchanged ordinary trace. -/
theorem original_file_root_gate_precedes_the_ordinary_first_probe
    (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (auth : AuthoredFile b f) (call : CallAt f q c) :
    ∃ p ss reached flag observed, rosterOriginal b q = some (p,ss) ∧
      ExactOriginalRoster b f q c p ss ∧
      readOriginalDemandRoot b q = some reached ∧ checkRoot b q = some flag ∧
      guardOriginalFirstProbe b q = some observed ∧
      ExactGuardedOutcome b f q c p ss reached flag observed := by
  obtain ⟨p,ss,reached,flag,roster,exactRoster,root,decision,meaning⟩ :=
    unchanged_scoped_original_prehead_root_check_holds b f q c auth call
  by_cases stops : flag = some true
  · subst flag
    cases reached with
    | none => exact False.elim meaning
    | some witness =>
      obtain ⟨d,h⟩ := witness
      cases h with
      | named i k port =>
        have absent := meaning.2.2.2.1
        change readField b q = some none at absent
        simp [checkRoot,readCoverBit,root,absent,ordinary_singleton_bit_decides_its_nonempty_self_arc] at decision
      | recordRoot i l entry port =>
        have physical := meaning.2.2.2.1
        obtain ⟨step,field,_,_,_,_,_,_⟩ := physical
        refine ⟨p,ss,_,_,.stopsAtRecursiveRoot d (.recordRoot i l entry port) step,
          roster,exactRoster,root,decision,?_,rfl,rfl,⟨i,l,entry,port,rfl⟩,field,meaning⟩
        simp [guardOriginalFirstProbe,decision,root,field]
  · obtain ⟨p',ss',t,roster',_,old,exactOld⟩ :=
      unchanged_scoped_s5b_original_first_inspection_holds b f q c auth call
    obtain ⟨eqP,eqS⟩ := Prod.mk.inj (Option.some.inj (roster.symm.trans roster'))
    subst p'
    subst ss'
    refine ⟨p,ss,reached,flag,.ordinaryProbe t,roster,exactRoster,root,decision,
      ?_,stops,old,exactOld,meaning⟩
    cases flag with
    | none => simp [guardOriginalFirstProbe,decision,old]
    | some bit =>
      cases bit with
      | false => simp [guardOriginalFirstProbe,decision,old]
      | true => exact False.elim (stops rfl)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
