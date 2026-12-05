import Yulang.GeneralDeclarativeI65I74SurfaceA2I134AliasObserver655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

structure AliasGrant655 where
  alias : String
  output : FileSite
  input : FileSite
  resolvedType : FileSite
  nominal : String
  deriving DecidableEq, Repr

inductive DelayPhase655 where
  | issue (grant : AliasGrant655)
  | openDemand (grant : AliasGrant655)
  deriving DecidableEq, Repr

/-- This small replay interface rejects open-before-issue, wrong
issuer/input/type provenance, and a reordered receipt. It is not
a solver and cannot decide that an unknown alias has a type. -/
def checkGrantTrace655 : List DelayPhase655 → Bool
  | [] => true
  | [.issue a,.openDemand b] => a == b
  | _ => false

inductive SameGrantTrace655 : List DelayPhase655 → Prop where
  | parked : SameGrantTrace655 []
  | reopened (g : AliasGrant655) : SameGrantTrace655 [.issue g,.openDemand g]

theorem grant_trace_exact655 (xs : List DelayPhase655) :
    checkGrantTrace655 xs = true ↔ SameGrantTrace655 xs := by
  constructor
  · intro h
    unfold checkGrantTrace655 at h
    split at h
    · exact .parked
    · rename_i a b
      have eq : a = b := beq_iff_eq.mp h
      cases eq
      exact .reopened a
    · contradiction
  · intro written
    cases written <;> simp [checkGrantTrace655]

def publishedAlias655 (plan : DemandPair655) (upstream : ClosedProduction655) (actual : String) :
    AliasGrant655 :=
  ⟨plan.binder,aliasOutput655 plan,aliasInput655 plan,upstream.tokens.typeAt,actual⟩

def delayEvents655 (a : SelectedDelay655) : List DelayPhase655 :=
  match a.evidence with
  | .selfOnly | .providerNotClosed _ => []
  | .reopened p n _ =>
    let grant := publishedAlias655 a.plan p n
    [.issue grant,.openDemand grant]

def PhaseEventsWritten655 (a : SelectedDelay655) (tape : List DelayPhase655) : Prop :=
  ((a.evidence = .selfOnly ∨ ∃ seed, a.evidence = .providerNotClosed seed) ∧ tape = []) ∨
  (∃ up n later, a.evidence = .reopened up n later ∧
    tape = [.issue (publishedAlias655 a.plan up n),.openDemand (publishedAlias655 a.plan up n)])

theorem delay_events_exact655 (a : SelectedDelay655) (tape : List DelayPhase655) :
    delayEvents655 a = tape ↔ PhaseEventsWritten655 a tape := by
  cases h : a.evidence with
  | selfOnly => simp [delayEvents655,PhaseEventsWritten655,h,eq_comm]
  | providerNotClosed s => simp [delayEvents655,PhaseEventsWritten655,h,eq_comm]
  | reopened p n r =>
    constructor
    · intro same
      exact .inr ⟨p,n,r,h,by simpa [delayEvents655,h] using same.symm⟩
    · rintro (⟨bad,_⟩ | ⟨a,k,b,e,rec⟩)
      · rcases bad with w | ⟨i,w⟩
        · rw [h] at w; contradiction
        · rw [h] at w; contradiction
      · have eq := DelayedEvidence655.reopened.inj (h.symm.trans e)
        obtain ⟨rfl,rfl,rfl⟩ := eq
        simpa [delayEvents655,h] using rec.symm

theorem delay_events_causally_ordered655 (a : SelectedDelay655) :
    SameGrantTrace655 (delayEvents655 a) := by
  cases h : a.evidence with
  | selfOnly => simpa only [delayEvents655,h] using SameGrantTrace655.parked
  | providerNotClosed n => simpa only [delayEvents655,h] using SameGrantTrace655.parked
  | reopened p n r =>
    simpa only [delayEvents655,h] using SameGrantTrace655.reopened (publishedAlias655 a.plan p n)

private theorem selected_open_grant655 {a : SelectedDelay655} {g : AliasGrant655}
    (openEvent : DelayPhase655.openDemand g ∈ delayEvents655 a) :
    ∃ up n later, a.evidence = .reopened up n later ∧ g = publishedAlias655 a.plan up n := by
  cases h : a.evidence with
  | selfOnly => simp [delayEvents655,h] at openEvent
  | providerNotClosed _ => simp [delayEvents655,h] at openEvent
  | reopened p n later =>
    refine ⟨p,n,later,rfl,?_⟩
    simpa [delayEvents655,h,eq_comm] using openEvent

theorem opened_grant_has_original_source655 {files : List OriginalFile} {q : OriginalOccurrence}
    {r : MixedRoleResult655} {a : SelectedDelay655} {g : AliasGrant655}
    (written : MixedRoleWritten655 files q r) (attached : r.delayed = some a)
    (opened : DelayPhase655.openDemand g ∈ delayEvents655 a) :
    delayEvents655 a = [.issue g,.openDemand g] ∧
    WindowInOriginal files ("'" ++ g.alias).toUTF8 g.output ∧
    WindowInOriginal files ("'" ++ g.alias).toUTF8 g.input ∧
    WindowInOriginal files g.nominal.toUTF8 g.resolvedType := by
  have delay := written.2
  rw [attached] at delay
  obtain ⟨s,rs,_,pair⟩ := selected_delay_original_pair655 written.1 delay
  have ⟨locIn,locOut,_⟩ := alias_physical_windows655 pair
  obtain ⟨up,n,later,origin,rfl⟩ := selected_open_grant655 opened
  obtain ⟨_,_,_,_,phase⟩ := delay
  rw [origin] at phase
  obtain ⟨seed,actual,closed,meaning,down⟩ := phase
  have typed := closed.2.2.1
  obtain ⟨_,_,_,bytes⟩ := typed
  refine ⟨by simp [delayEvents655,origin],locIn,locOut,?_⟩
  change WindowInOriginal files n.toUTF8 up.tokens.typeAt
  exact meaning.symm ▸ bytes.2

def sourceDelay655 (view : FinalView655) : Option SelectedDelay655 :=
  match view.ruling with
  | .prior _ => none
  | .delayed r => r.delayed

def observedEvents655 (view : FinalView655) : List DelayPhase655 :=
  (sourceDelay655 view).elim [] delayEvents655

/-- Checking internal chronology alone does not authorize a submitted
grant. The external interface checks the original result and its exact
tape, so two equal forged events still cannot furnish an original use. -/
def checkBoundGrantTrace655 (files : List OriginalFile) (q : OriginalOccurrence)
    (view : FinalView655) (tape : List DelayPhase655) : Bool :=
  checkFinalView655 files q view && decide (tape = observedEvents655 view)

def BoundGrantTraceWritten655 (files : List OriginalFile) (q : OriginalOccurrence)
    (view : FinalView655) (tape : List DelayPhase655) : Prop :=
  FinalViewWritten655 files q view ∧
    match sourceDelay655 view with
    | none => tape = []
    | some a => PhaseEventsWritten655 a tape

theorem checked_bound_grant_trace_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (view : FinalView655) (tape : List DelayPhase655) :
    checkBoundGrantTrace655 files q view tape = true ↔ BoundGrantTraceWritten655 files q view tape := by
  simp only [checkBoundGrantTrace655,Bool.and_eq_true,decide_eq_true_eq,
    checked_final_view_exact655,BoundGrantTraceWritten655]
  cases found : sourceDelay655 view with
  | none => simp [observedEvents655,found]
  | some a =>
    simp only [observedEvents655,found,Option.elim]
    exact and_congr_right' (eq_comm.trans (delay_events_exact655 _ _))

theorem checked_open_has_earlier_original_issue655 {files : List OriginalFile} {q : OriginalOccurrence}
    {view : FinalView655} {tape : List DelayPhase655} {g : AliasGrant655}
    (okay : checkBoundGrantTrace655 files q view tape = true)
    (used : DelayPhase655.openDemand g ∈ tape) :
    tape = [.issue g,.openDemand g] ∧
    WindowInOriginal files ("'" ++ g.alias).toUTF8 g.output ∧
    WindowInOriginal files ("'" ++ g.alias).toUTF8 g.input ∧
    WindowInOriginal files g.nominal.toUTF8 g.resolvedType := by
  obtain ⟨written,phase⟩ := (checked_bound_grant_trace_exact655 _ _ _ _).mp okay
  cases ruling : view.ruling with
  | prior a =>
    have empty : tape = [] := by simpa [sourceDelay655,ruling] using phase
    rw [empty] at used
    simp at used
  | delayed r =>
    cases attached : r.delayed with
    | none =>
      have empty : tape = [] := by simpa [sourceDelay655,ruling,attached] using phase
      rw [empty] at used
      simp at used
    | some delay =>
      have authored : PhaseEventsWritten655 delay tape := by simpa [sourceDelay655,ruling,attached] using phase
      have trace := (delay_events_exact655 _ _).mpr authored
      have opened : .openDemand g ∈ delayEvents655 delay := trace.symm ▸ used
      have old := written.1
      rw [ruling] at old
      obtain ⟨seq,outAt,inAt,tyAt⟩ := opened_grant_has_original_source655 old.2.2 attached opened
      exact ⟨trace.symm.trans seq,outAt,inAt,tyAt⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
