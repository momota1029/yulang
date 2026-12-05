import SharedGraph659
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Occurrence656

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659

def ordinaryInput (v : FinalView655) : Option InputRead :=
  match v.ruling with
  | .prior p => match p.retained.priority with
    | .role r => match r.result.judgment with
      | .elected x => some x.inputs.source
      | .staticRejected _ => none
    | .upper _ => none
  | .delayed _ => none

theorem ordinary_input_is_original659 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} (w : FinalViewWritten655 files q v) {p : InputRead}
    (read : ordinaryInput v = some p) : SourceIngress files q p := by
  cases rule : v.ruling with
  | delayed _ => simp [ordinaryInput,rule] at read
  | prior r =>
    have hw := w.1
    rw [rule] at hw
    have ret : AttestedPriorityWritten655 files q r := hw
    obtain ⟨f,orig,written,_⟩ := ret.1
    cases shape : r.retained.priority with
    | upper _ => simp [ordinaryInput,rule,shape] at read
    | role roleView =>
      rw [shape] at written
      have ob : OriginalObservationWritten files q roleView := written.2
      cases judge : roleView.result.judgment with
      | staticRejected _ => simp [ordinaryInput,rule,shape,judge] at read
      | elected e =>
        have typed := ob.1
        unfold OriginalResultWritten at typed
        rw [judge] at typed
        have auth : TypedElectionWritten files q e := typed.1
        have eq : e.inputs.source = p := by
          simpa [ordinaryInput,rule,shape,judge] using read
        rw [← eq]
        exact auth.2.2.1.1

theorem independent_graph_is_unique659 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : InputRead} (orig : SourceIngress files q p) (g : SharedGraph) :
    GraphWritten files q g ↔ g = makeGraph p := by
  rw [← make_graph_exact659]
  have r := (source_ingress_exact _ _ _).mpr orig
  simp [runGraph,r,eq_comm]

structure JointReport where
  decision : FinalView655
  rows : Option SharedGraph
  deriving DecidableEq, Repr

def runJoint (files : List OriginalFile) (q : OriginalOccurrence) : Option JointReport :=
  (runFinalView655 files q).map (fun v => ⟨v,(ordinaryInput v).map makeGraph⟩)

def RowExtensionWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (v : FinalView655) (g : Option SharedGraph) : Prop :=
  match ordinaryInput v with
  | none => g = none
  | some _ => ∃ p, g = some p ∧ GraphWritten files q p

def JointWritten (files : List OriginalFile) (q : OriginalOccurrence) (jr : JointReport) : Prop :=
  FinalViewWritten655 files q jr.decision ∧ RowExtensionWritten files q jr.decision jr.rows

/-- A row report is required for all actually observed ordinary elections,
even no match or ambiguity. Diagnostics and other previously supported
paths preserve the entire old result without an invented row report. -/
theorem joint_report_exact659 (files : List OriginalFile) (q : OriginalOccurrence) (jr : JointReport) :
    runJoint files q = some jr ↔ JointWritten files q jr := by
  cases jr with
  | mk v rows =>
    constructor
    · intro h
      obtain ⟨t,found,equ⟩ := Option.map_eq_some_iff.mp h
      cases equ
      have vw := (final_view_exact655 _ _ _).mp found
      refine ⟨vw,?_⟩
      cases inp : ordinaryInput v with
      | none => simp [RowExtensionWritten,inp]
      | some p =>
        have scope := ordinary_input_is_original659 vw inp
        simp only [RowExtensionWritten,inp,Option.map_some]
        exact ⟨makeGraph p,rfl,(independent_graph_is_unique659 scope _).mpr rfl⟩
    · rintro ⟨vw,extra⟩
      have old := (final_view_exact655 _ _ _).mpr vw
      have there : rows = (ordinaryInput v).map makeGraph := by
        cases inp : ordinaryInput v with
        | none => simpa [RowExtensionWritten,inp] using extra
        | some p =>
          have scope := ordinary_input_is_original659 vw inp
          have : ∃ g, rows = some g ∧ GraphWritten files q g := by
            simpa [RowExtensionWritten,inp] using extra
          obtain ⟨g,rr,ok⟩ := this
          exact rr.trans (congrArg some ((independent_graph_is_unique659 scope _).mp ok))
      simp [runJoint,old,there]

theorem joint_preserves_previous659 (files : List OriginalFile) (q : OriginalOccurrence) :
    (runJoint files q).map JointReport.decision = runFinalView655 files q := by
  cases h : runFinalView655 files q <;> simp [runJoint,h]

def checkJoint (files : List OriginalFile) (q : OriginalOccurrence) (jr : JointReport) : Bool :=
  decide (runJoint files q = some jr)

theorem checked_joint_exact659 (files : List OriginalFile) (q : OriginalOccurrence) (jr : JointReport) :
    checkJoint files q jr = true ↔ JointWritten files q jr := by
  simp only [checkJoint,decide_eq_true_eq,joint_report_exact659]

#print axioms ordinary_input_is_original659
#print axioms independent_graph_is_unique659
#print axioms joint_report_exact659
#print axioms joint_preserves_previous659
#print axioms checked_joint_exact659
end C659
