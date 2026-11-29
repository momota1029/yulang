import Yulang.GeneralDeclarativeI65I74G07OrderedTreeReplay509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeDemand320 (Demand)
open GeneralSourceState (Output)

private def captureEq509 : DecidableEq Capture
  | ⟨a,b,c⟩,⟨d,e,f⟩ => decidable_of_iff (a=d ∧ b=e ∧ c=f) (by simp [Capture.mk.injEq])

private def outputEq509 : DecidableEq Output
  | ⟨n,i⟩,⟨m,j⟩ => decidable_of_iff (n=m ∧ i=j) (by simp [Output.mk.injEq])

private def demandEq509 : DecidableEq Demand := by
  letI := captureEq509
  letI := outputEq509
  intro d e
  obtain ⟨r,args,out⟩ := d
  obtain ⟨s,as,os⟩ := e
  exact decidable_of_iff (r=s ∧ args=as ∧ out=os) (by simp [Demand.mk.injEq])

def requestEq509 : DecidableEq I72.Request := by
  letI := demandEq509
  intro x y
  obtain ⟨p,d⟩ := x
  obtain ⟨q,e⟩ := y
  exact decidable_of_iff (p=q ∧ d=e) (by simp [GeneralDeclarativeI65.Request.mk.injEq])

abbrev PhysicalEvent509 (p : FullProblem) := Σ q : I72.Request, ActualEventCell509 p q

/-- An unfiltered physical index and the entire original realized demand
must agree. The placement, candidate and write information is carried by
the separately certified row, never by the Nat token. -/
def readOriginalEventTable509 {p : FullProblem} (ls : List (PhysicalEvent509 p)) :
    ReadActualEvents509 p := fun q index =>
  letI := requestEq509
  match ls[index]? with
  | none => none
  | some ⟨source,val⟩ =>
    if same : source = q then some (same ▸ val) else none

theorem physical_event_table_replays_its_whole_same_request_and_no_other509 {p : FullProblem}
    (ls : List (PhysicalEvent509 p)) (q : I72.Request) (index : Nat) (e : ActualEventCell509 p q) :
    readOriginalEventTable509 ls q index = some e ↔ ls[index]? = some ⟨q,e⟩ := by
  letI := requestEq509
  cases atRow : ls[index]? with
  | none => simp [readOriginalEventTable509,atRow]
  | some cell =>
    obtain ⟨src,val⟩ := cell
    by_cases equal : src = q
    · subst src
      simp [readOriginalEventTable509,atRow]
    · constructor
      · intro success
        simp [readOriginalEventTable509,atRow,equal] at success
      · intro same
        exact False.elim (equal (congrArg Sigma.fst (Option.some.inj same)))

theorem replay_iff_every_original_node_is_at_a_certified_physical_index509 {p q d}
    (ls : List (PhysicalEvent509 p)) (t : OriginalSelectedTree508 p q d) :
    (∃ w, replayOriginalTree509 (readOriginalEventTable509 ls) q w = some ⟨d,t⟩) ↔
    OriginalTreeAddressed509 (readOriginalEventTable509 ls) t :=
  wire_replay_exists_exactly_for_the_original_catalogue_tree509 (readOriginalEventTable509 ls) t

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
